"""Recalcula en forma independiente las tres envolventes de MargenesFrontera.lean."""

import argparse
from fractions import Fraction as Q
import json
from math import factorial, lcm
from pathlib import Path


def hyperbolic_bounds(x: Q, parity: int, terms: int = 40) -> tuple[Q, Q]:
    """Suma potencias pares o impares y acota la cola por una serie geométrica."""
    low = sum((x ** k / factorial(k) for k in range(parity, 2*terms + parity, 2)), Q(0))
    k = 2*terms + parity
    ratio = x*x / ((k + 1)*(k + 2))
    if not 0 <= ratio < 1:
        raise ValueError("La cota de la cola requiere una razón menor que uno")
    return low, low + x**k / factorial(k) / (1 - ratio)


def audit(parameters: dict) -> dict:
    P = parameters['P']
    grid = 4*P
    widths = parameters["WS_NUM"]
    masses = list(map(lambda m: Q(m, parameters["LAM_DEN"]), parameters["LS_INT"]))
    if (len(widths) != len(masses) or sum(masses) != 1 or any(m <= 0 for m in masses)
            or any(not 0 < w <= P for w in widths)):
        raise ValueError("Núcleo inválido")
    wk1, wk2 = parameters["W1_INT"], parameters["W2_INT"]
    den = parameters["W_DEN"]
    c = Q(parameters["C_NUM"], parameters["C_DEN"])
    if len(wk1) != P+1 or len(wk2) != P+1 or min(c, den) <= 0:
        raise ValueError("Testigos inválidos")
    kernel = [sum((m * Q(grid*max(w-t, 0), w*w) for w, m in zip(widths, masses)), Q(0))
              for t in range(2*P+1)]
    kd = lcm(*(u.denominator for u in kernel))
    kn = [int(u*kd) for u in kernel]
    # Los índices negativos aportan por reflexión. En cero se suma el doble.
    def potential(w: list[int]) -> list[int]:
        return [sum(w[j]*(kn[abs(k-j)] + kn[k+j]) for j in range(P+1))
                for k in range(P+1)]

    v1, v2 = potential(wk1), potential(wk2)
    m1 = Q(min(v1), den*kd)
    if m1 <= 0 or any(Q(x, den*kd) < hyperbolic_bounds(Q(16*k, grid), 0)[1]
                       for k, x in enumerate(v2)):
        raise ValueError("Los potenciales no dominan a los testigos requeridos")
    q11 = Q(sum(x*y for x, y in zip(wk1, v1)), den*den*kd)
    q12 = Q(sum(x*y for x, y in zip(wk1, v2)), den*den*kd)
    q22 = Q(sum(x*y for x, y in zip(wk2, v2)), den*den*kd)
    det = q11*q22 - q12*q12
    numerator, denominator = 1-c*q22, q11-c*det
    if min(det, numerator, denominator) <= 0:
        raise ValueError("Fallaron los signos del complemento de Schur")
    energy = m1*m1*numerator / denominator
    sinh_lo, sinh_hi = hyperbolic_bounds(Q(8), 1)
    mu_lo, mu_hi = 1-c*sinh_hi/8, 1-c*sinh_lo/8
    w = [Q(k, grid) for k in widths]
    nk = sum((mi*mj*(1-min(a, b)/(3*max(a, b)))/max(a, b)
              for mi, a in zip(masses, w) for mj, b in zip(masses, w)), Q(0))
    cross = sum((m*2*(hyperbolic_bounds(16*a, 0)[0]-1)/(16*a)**2
                 for m, a in zip(masses, w)), Q(0))
    norm_hi = nk - 2*c*cross + c*c*(Q(1, 2) + hyperbolic_bounds(Q(16), 1)[1]/32)
    variance = norm_hi - mu_lo*mu_lo
    target = Q(parameters["TARGET_M0"])
    gap = energy - target - mu_hi
    margin = gap*gap - (target-1)*variance
    if not min(mu_lo, variance, gap, margin) > 0:
        raise ValueError("El certificado no cumple los márgenes de cierre")
    return {"S": str(target), "energia": str(energy), "media_superior": str(mu_hi),
            "varianza_superior": str(variance), "margen_exacto": str(margin)}



def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificado", type=Path)
    args = parser.parse_args()
    result = audit(json.loads(args.certificado.read_text(encoding="utf-8")))
    logs = Path(__file__).resolve().parents[1]/"logs"
    logs.mkdir(exist_ok=True)
    (logs/"inferior_independiente.json").write_text(json.dumps(result,indent=2),encoding="utf-8")
    print(json.dumps({"estado": "correcto", "S": result["S"], "margen": "positivo"}))


if __name__ == "__main__":
    main()
