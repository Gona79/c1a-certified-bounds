"""Generador y auditor exacto del certificado inferior 5-suave en P = 4096 (alpha = 16).

Optimiza una mezcla de nucleos triangulares con anchos 5-suaves (divisores de
4096 * 9 * 5 = 184320) mediante gradiente analitico acelerado por FFT, racionaliza
los parametros y audita todas las desigualdades en aritmetica racional exacta
(`fractions.Fraction`) con encerramientos hiperbolicos por serie de Taylor y cola
geometrica.

Modos de ejecucion:
  - `--auditar`: verifica un certificado JSON existente sin re-optimizar (por defecto).
  - `--generar`: ejecuta la optimizacion completa L-BFGS-B y guarda el JSON resultante.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import time
import numpy as np
from scipy import linalg, optimize


RAIZ = Path(__file__).resolve().parents[3]
JSON_DEFECTO = (
    RAIZ
    / "c_prototipado"
    / "experimentos"
    / "P12"
    / "datos"
    / "frontera_inferior_13116928.json"
)


def eval_threshold_and_partials(
    E: float, mu: float, V: float
) -> tuple[float, float, float, float]:
    """Calcula el umbral L del cierre cuadratico y sus derivadas parciales."""
    A = E - mu - 1.0
    if A <= 0.0 or V <= 1e-15:
        return 0.0, 0.0, 0.0, 0.0
    disc = V * V + 4.0 * V * A
    if disc <= 0.0:
        return 0.0, 0.0, 0.0, 0.0
    s = 0.5 * (-V + math.sqrt(disc))
    L = (E - mu) - s
    denom = 2.0 * s + V
    return L, 2.0 * s / denom, -2.0 * s / denom, -(L - 1.0) / denom


def build_tent_kvecs(P: int, widths_int: np.ndarray) -> np.ndarray:
    """Evalua cada tienda normalizada en los desplazamientos enteros t = 0..2P."""
    grid = 4 * P
    t = np.arange(2 * P + 1, dtype=np.float64)
    out = np.empty((len(widths_int), 2 * P + 1), dtype=np.float64)
    for i, w in enumerate(widths_int):
        out[i] = (grid / (w * w)) * np.maximum(w - t, 0.0)
    return out


def tent_kernel_gram(w: np.ndarray) -> np.ndarray:
    """Matriz de Gram L^2 exacta entre tiendas triangulares normalizadas."""
    hi = np.maximum(w[:, None], w[None, :])
    lo = np.minimum(w[:, None], w[None, :])
    return (1.0 - lo / (3.0 * hi)) / hi


def tent_cosh_inner(w: np.ndarray, alpha: float) -> np.ndarray:
    """Producto interno exacto <T_{w_i}, cosh(alpha t)> en [-1/2, 1/2]."""
    aw = alpha * w
    return 2.0 * (np.cosh(aw) - 1.0) / (aw * aw)


def fast_dE_dk(w_star: np.ndarray) -> np.ndarray:
    """Calcula dE/dk[t] para t = 0..2P en O(P log P) mediante rfft 1D."""
    n = len(w_star)
    P = n - 1
    m = 1
    while m < 2 * n:
        m <<= 1
    fw = np.fft.rfft(w_star, n=m)
    conv_w = np.fft.irfft(fw * fw, n=m)[: 2 * P + 1]
    corr_0 = np.fft.irfft(fw * np.conj(fw), n=m)
    dE_dk = conv_w.copy()
    dE_dk[0] += corr_0[0]
    dE_dk[1 : P + 1] += 2.0 * corr_0[1 : P + 1]
    return dE_dk


def hyperbolic_bounds(x: Q, parity: int, terms: int = 45) -> tuple[Q, Q]:
    """Suma potencias pares (cosh) o impares (sinh) y acota la cola geometrica."""
    low = Q(0)
    term = Q(1) if parity == 0 else x
    x2 = x * x
    k = parity
    for _ in range(terms):
        low += term
        term = term * x2 / ((k + 1) * (k + 2))
        k += 2
    ratio = x2 / ((k + 1) * (k + 2))
    if not (0 <= ratio < 1):
        raise ValueError(f"Razon de cola invalida: {ratio}")
    return low, low + term / (1 - ratio)


def exact_rational_audit(
    P: int,
    widths_int: list[int],
    ls_int: list[int],
    lam_den: int,
    w1_int: list[int],
    w2_int: list[int],
    w_den: int,
    c_num: int,
    c_den: int,
    alpha_num: int,
    alpha_den: int,
) -> dict[str, object]:
    """Auditoria exacta en Q (sin flotantes) para P arbitrario y alpha racional."""
    t0 = time.perf_counter()
    grid = 4 * P
    alpha = Q(alpha_num, alpha_den)
    masses = [Q(m, lam_den) for m in ls_int]
    if len(widths_int) != len(masses) or sum(masses) != 1 or any(m <= 0 for m in masses):
        raise ValueError("Masas del nucleo invalidas")
    if any(not (0 < w <= P) for w in widths_int):
        raise ValueError("Anchos del nucleo fuera de (0, P]")
    if len(w1_int) != P + 1 or len(w2_int) != P + 1:
        raise ValueError("Longitud de testigos invalida")
    c = Q(c_num, c_den)
    if c <= 0 or w_den <= 0:
        raise ValueError("Parametros c o w_den invalidos")

    kernel = [
        sum(
            (m * Q(grid * max(w - t, 0), w * w) for w, m in zip(widths_int, masses)),
            Q(0),
        )
        for t in range(2 * P + 1)
    ]
    kd = math.lcm(*(u.denominator for u in kernel))
    kn = [int(u * kd) for u in kernel]

    def exact_matvec_int(w_vec: list[int]) -> list[int]:
        max_w = max(abs(x) for x in w_vec)
        max_k = max(kn)
        bound = (P + 1) * max_w * max_k + 1
        bits = bound.bit_length() + 2
        B = 1 << bits
        ks = [kn[abs(d)] for d in range(-P, P + 1)]
        krev = [kn[2 * P - t] for t in range(2 * P + 1)]

        def pack_nonneg(seq: list[int]) -> int:
            n = len(seq)
            if n == 0:
                return 0
            if n == 1:
                return seq[0]
            mid = n // 2
            return pack_nonneg(seq[:mid]) + (
                pack_nonneg(seq[mid:]) << (bits * mid)
            )

        def pack_signed(seq: list[int]) -> tuple[int, int]:
            pos = [x if x > 0 else 0 for x in seq]
            neg = [-x if x < 0 else 0 for x in seq]
            return pack_nonneg(pos), pack_nonneg(neg)

        def unpack_range(val: int, start: int, count: int) -> list[int]:
            val >>= bits * start
            mask = B - 1
            out = [0] * count
            for i in range(count):
                out[i] = val & mask
                val >>= bits
            return out

        wp, wn = pack_signed(w_vec)
        p_ks = pack_nonneg(ks)
        p_krev = pack_nonneg(krev)
        cp = unpack_range(wp * p_ks, P, P + 1)
        cn = unpack_range(wn * p_ks, P, P + 1)
        vp = unpack_range(wp * p_krev, P, P + 1)
        vn = unpack_range(wn * p_krev, P, P + 1)
        return [
            (cp[k] - cn[k]) + (vp[P - k] - vn[P - k]) for k in range(P + 1)
        ]

    v1 = exact_matvec_int(w1_int)
    v2 = exact_matvec_int(w2_int)

    for check_k in (0, P // 2, P):
        direct1 = sum(
            w1_int[j] * (kn[abs(check_k - j)] + kn[check_k + j])
            for j in range(P + 1)
        )
        direct2 = sum(
            w2_int[j] * (kn[abs(check_k - j)] + kn[check_k + j])
            for j in range(P + 1)
        )
        if v1[check_k] != direct1 or v2[check_k] != direct2:
            raise AssertionError("Discrepancia Kronecker frente a suma directa")

    m1 = Q(min(v1), w_den * kd)
    if m1 <= 0:
        raise ValueError(f"m1 no positivo: {float(m1)}")

    min_slack_v2 = None
    for k in range(P + 1):
        _, ch_hi = hyperbolic_bounds(alpha * Q(k, grid), 0, terms=30)
        slack = Q(v2[k], w_den * kd) - ch_hi
        if slack < 0:
            raise ValueError(f"v2 fallo en nodo k={k}: slack={float(slack):.3e}")
        if min_slack_v2 is None or slack < min_slack_v2:
            min_slack_v2 = slack

    q11 = Q(sum(x * y for x, y in zip(w1_int, v1)), w_den * w_den * kd)
    q12 = Q(sum(x * y for x, y in zip(w1_int, v2)), w_den * w_den * kd)
    q22 = Q(sum(x * y for x, y in zip(w2_int, v2)), w_den * w_den * kd)
    det = q11 * q22 - q12 * q12
    num = 1 - c * q22
    den = q11 - c * det
    if min(det, num, den) <= 0:
        raise ValueError("Fallaron signos de Schur")
    energy = m1 * m1 * num / den

    half_a = alpha / 2
    sh_half_lo, sh_half_hi = hyperbolic_bounds(half_a, 1, terms=45)
    mu_lo = 1 - c * sh_half_hi / half_a
    mu_hi = 1 - c * sh_half_lo / half_a
    if mu_lo <= 0:
        raise ValueError("mu_lo <= 0")

    w_q = [Q(k, grid) for k in widths_int]
    nk = sum(
        (
            mi * mj * (1 - min(a, b) / (3 * max(a, b))) / max(a, b)
            for mi, a in zip(masses, w_q)
            for mj, b in zip(masses, w_q)
        ),
        Q(0),
    )
    cross_lo = sum(
        (
            m * 2 * (hyperbolic_bounds(alpha * a, 0, terms=45)[0] - 1)
            / ((alpha * a) ** 2)
            for m, a in zip(masses, w_q)
        ),
        Q(0),
    )
    _, sh_a_hi = hyperbolic_bounds(alpha, 1, terms=55)
    norm_hi = nk - 2 * c * cross_lo + c * c * (Q(1, 2) + sh_a_hi / (2 * alpha))
    var_hi = norm_hi - mu_lo * mu_lo

    lo_int, hi_int = 10_000_000, 14_000_000
    while lo_int + 1 < hi_int:
        mid = (lo_int + hi_int) // 2
        L_q = Q(mid, 10_000_000)
        s = energy - L_q - mu_hi
        if s > 0 and s * s > (L_q - 1) * var_hi:
            lo_int = mid
        else:
            hi_int = mid
    L_cert = Q(lo_int, 10_000_000)
    s_cert = energy - L_cert - mu_hi
    margin = s_cert * s_cert - (L_cert - 1) * var_hi
    if not (s_cert > 0 and margin > 0):
        raise ValueError("Fallo el margen cuadratico de cierre")

    return {
        "P": P,
        "L_cert": str(L_cert),
        "L_float": float(L_cert),
        "C_cert": str(L_cert / 2),
        "kd": kd,
        "E_lo": float(energy),
        "mu_hi": float(mu_hi),
        "var_hi": float(var_hi),
        "margin": float(margin),
        "m1": float(m1),
        "min_slack_v2": float(min_slack_v2),
        "audit_seconds": round(time.perf_counter() - t0, 3),
    }


def smooth_widths(P: int) -> np.ndarray:
    """Divisores 5-suaves de P * 9 * 5 en [1, P]."""
    vals = set()
    p2 = 1
    while p2 <= P:
        for p3 in (1, 3, 9):
            for p5 in (1, 5):
                v = p2 * p3 * p5
                if 1 <= v <= P:
                    vals.add(v)
        p2 *= 2
    return np.array(sorted(vals), dtype=int)


def auditar_archivo(ruta: Path) -> dict[str, object]:
    """Audita en Q un archivo JSON de certificado inferior."""
    d = json.loads(ruta.read_text(encoding="utf-8"))
    res = exact_rational_audit(
        int(d["P"]),
        [int(v) for v in d["WS_NUM"]],
        [int(v) for v in d["LS_INT"]],
        int(d["LAM_DEN"]),
        [int(v) for v in d["W1_INT"]],
        [int(v) for v in d["W2_INT"]],
        int(d["W_DEN"]),
        int(d["C_NUM"]),
        int(d["C_DEN"]),
        int(d["ALPHA_NUM"]),
        int(d["ALPHA_DEN"]),
    )
    objetivo = Q(d["TARGET_M0"])
    if Q(res["L_cert"]) < objetivo:
        raise ValueError(
            f"El umbral certificado {res['L_cert']} es menor que TARGET_M0={objetivo}"
        )
    res["TARGET_M0"] = str(objetivo)
    return res


def generar_certificado(salida: Path, maxiter: int = 180) -> dict[str, object]:
    """Optimiza desde cero el certificado 5-suave en P = 4096 y lo audita."""
    t0 = time.perf_counter()
    P = 4096
    ws = smooth_widths(P)
    w = ws.astype(np.float64) / (4.0 * P)
    G_k = tent_kernel_gram(w)
    tent_kvecs = build_tent_kvecs(P, ws)
    x = np.arange(P + 1, dtype=np.float64) / (4.0 * P)
    idx = np.arange(P + 1)
    idx_diff = np.abs(idx[:, None] - idx[None, :])
    idx_sum = idx[:, None] + idx[None, :]
    alpha_val = 16.0
    tc = tent_cosh_inner(w, alpha_val)
    s_val = 2.0 * math.sinh(0.5 * alpha_val) / alpha_val
    nh = 0.5 + math.sinh(alpha_val) / (2.0 * alpha_val)
    B = np.empty((P + 1, 2), dtype=np.float64)
    B[:, 0] = 1.0
    B[:, 1] = np.cosh(alpha_val * x)
    K_len = len(ws)

    m0 = w**1.5
    m0 /= m0.sum()
    c0 = 0.00078

    def obj_and_grad(theta: np.ndarray) -> tuple[float, np.ndarray]:
        logits = theta[:K_len]
        logits = logits - np.max(logits)
        em = np.exp(logits)
        m = em / np.sum(em)
        c = math.exp(float(np.clip(theta[-1], -30.0, 2.0)))

        kvec = m @ tent_kvecs
        M_K = kvec[idx_diff] + kvec[idx_sum]
        try:
            c_fac, low = linalg.cho_factor(M_K, lower=True, check_finite=False)
            W = linalg.cho_solve((c_fac, low), B, check_finite=False)
        except linalg.LinAlgError:
            return 1.0, np.zeros_like(theta)

        Q_mat = B.T @ W
        q11, q12, q22 = Q_mat[0, 0], Q_mat[0, 1], Q_mat[1, 1]
        det = q11 * q22 - q12 * q12
        num = 1.0 - c * q22
        den = q11 - c * det
        if det <= 0.0 or num <= 0.0 or den <= 0.0:
            return 1.0, np.zeros_like(theta)
        E = num / den
        Qinv = np.array([[q22, -q12], [-q12, q11]]) / det
        H = Qinv - np.array([[0.0, 0.0], [0.0, c]])
        try:
            hinv_e0 = linalg.solve(H, np.array([1.0, 0.0]), assume_a="pos")
        except linalg.LinAlgError:
            return 1.0, np.zeros_like(theta)
        u = E * hinv_e0
        z = Qinv @ u
        w_star = W @ z
        dE_dk = fast_dE_dk(w_star)
        dE_dm = tent_kvecs @ dE_dk
        dE_dc = -(u[1] ** 2)

        mu = 1.0 - c * s_val
        Gm = G_k @ m
        nk = float(m @ Gm)
        cross = float(m @ tc)
        V = nk - 2.0 * c * cross + c * c * nh - mu * mu
        L, dL_dE, dL_dmu, dL_dV = eval_threshold_and_partials(E, mu, V)
        if L <= 0.0:
            return 1.0, np.zeros_like(theta)

        c_mu = dL_dmu - 2.0 * mu * dL_dV
        dL_dm = dL_dE * dE_dm + dL_dV * (2.0 * Gm - 2.0 * c * tc)
        dL_dlogits = m * (dL_dm - float(m @ dL_dm))
        dL_dc = dL_dE * dE_dc + c_mu * (-s_val) + dL_dV * (
            -2.0 * cross + 2.0 * c * nh
        )
        return -L, -np.concatenate([dL_dlogits, np.array([c * dL_dc])])

    theta0 = np.concatenate(
        [np.log(np.maximum(m0, 1e-9)), np.array([math.log(c0)])]
    )
    res = optimize.minimize(
        obj_and_grad,
        theta0,
        jac=True,
        method="L-BFGS-B",
        bounds=[(-20.0, 20.0)] * K_len + [(-30.0, 2.0)],
        options={"maxiter": maxiter, "ftol": 1e-14, "gtol": 1e-10},
    )
    logits = res.x[:K_len]
    logits -= np.max(logits)
    m_opt = np.exp(logits)
    m_opt /= m_opt.sum()
    c_opt = math.exp(float(res.x[-1]))

    keep = (m_opt >= 1e-6) | (ws == 1)
    ws_k = ws[keep]
    m_k = m_opt[keep]
    m_k /= m_k.sum()

    lam_den = 1_000_000_000
    ls_int = [max(1, int(round(val * lam_den))) for val in m_k]
    ls_int[int(np.argmax(ls_int))] += lam_den - sum(ls_int)
    c_den = 1_000_000_000_000
    c_num = int(round(c_opt * c_den))

    tent_kvecs_k = build_tent_kvecs(P, ws_k)
    m_rat = np.array(ls_int, dtype=np.float64) / lam_den
    kvec_rat = m_rat @ tent_kvecs_k
    M_K_rat = kvec_rat[idx_diff] + kvec_rat[idx_sum]
    B_safe = B.copy()
    B_safe[:, 1] *= 1.0 + 3e-8
    W_rat = linalg.solve(M_K_rat, B_safe, assume_a="pos")

    w_den = 10_000_000_000
    w1_int = [int(round(val * w_den)) for val in W_rat[:, 0]]
    w2_int = [int(round(val * w_den)) for val in W_rat[:, 1]]

    grid = 4 * P
    kernel_q = [
        sum(
            (
                Q(m, lam_den) * Q(grid * max(int(wi) - t, 0), int(wi) * int(wi))
                for wi, m in zip(ws_k, ls_int)
            ),
            Q(0),
        )
        for t in range(2 * P + 1)
    ]
    kd = math.lcm(*(u.denominator for u in kernel_q))

    aud = exact_rational_audit(
        P,
        [int(v) for v in ws_k],
        ls_int,
        lam_den,
        w1_int,
        w2_int,
        w_den,
        c_num,
        c_den,
        16,
        1,
    )
    cert = {
        "P": P,
        "ALPHA_NUM": 16,
        "ALPHA_DEN": 1,
        "WS_NUM": [int(v) for v in ws_k],
        "LS_INT": ls_int,
        "LAM_DEN": lam_den,
        "W1_INT": w1_int,
        "W2_INT": w2_int,
        "W_DEN": w_den,
        "C_NUM": c_num,
        "C_DEN": c_den,
        "KD": kd,
        "TARGET_M0": aud["L_cert"],
    }
    salida.write_text(json.dumps(cert), encoding="utf-8")
    aud["total_seconds"] = round(time.perf_counter() - t0, 3)
    return aud


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--generar",
        action="store_true",
        help="Re-ejecuta la optimizacion L-BFGS-B y sobreescribe el JSON.",
    )
    parser.add_argument(
        "--archivo",
        type=Path,
        default=JSON_DEFECTO,
        help="Ruta al certificado JSON de entrada o salida.",
    )
    parser.add_argument("--maxiter", type=int, default=180)
    args = parser.parse_args()
    if args.generar:
        res = generar_certificado(args.archivo, maxiter=args.maxiter)
    else:
        res = auditar_archivo(args.archivo)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
