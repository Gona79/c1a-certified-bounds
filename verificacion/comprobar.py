"""Comprueba hashes y cotas racionales de los dos certificados."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verificacion/original"))
from generar_p4096_suave import auditar_archivo


def verify_upper(weights, expected_mass, expected_peak):
    n = len(weights)
    width = 14
    if n == 0 or any(type(x) is not int or x < 0 for x in weights):
        raise ValueError("Se requieren alturas naturales y un perfil no vacío")
    if sum(weights) != expected_mass or max(weights) >= 2**112:
        raise ValueError("Masa o altura declarada incorrecta")
    mass, amax = sum(weights), max(weights)
    if not mass > 0 or n*amax**2 >= 2**112:
        raise ValueError("La base no garantiza ausencia de acarreo")
    packed = int.from_bytes(b"".join(x.to_bytes(width,"little") for x in weights), "little")
    square = memoryview((packed*packed).to_bytes((2*n-1)*width, "little"))
    conv = [int.from_bytes(square[k:k+width], "little") for k in range(0,len(square),width)]
    peak, lag = max(conv), conv.index(max(conv))
    direct = sum(weights[i]*weights[lag-i] for i in range(max(0,lag-n+1),min(n-1,lag)+1))
    bound = Q(2*n*peak, mass**2)
    if (sum(conv) != mass**2 or direct != peak or peak != expected_peak):
        raise ValueError("No se reprodujo el certificado superior")
    return {"S": str(bound), "masa": mass, "pico_entero": peak, "indice": lag}


def main():
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        if sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Hash incorrecto en {name}")
    lower = auditar_archivo(ROOT / "certificados/inferior.json")
    blob = (ROOT / "certificados/superior.bin").read_bytes()
    if len(blob) != 14*262144:
        raise ValueError("Longitud de alturas incorrecta")
    weights = [int.from_bytes(blob[k:k+14],"little") for k in range(0,len(blob),14)]
    upper = verify_upper(weights,63766462834574519,11654047819092657266415513098)
    if upper["S"] != "6110077422976451092894456531124224/4066161782433173400478183764081361":
        raise ValueError("Cota superior inesperada")
    result = {"estado": "correcto", "inferior": lower, "superior": upper}
    (ROOT / "logs").mkdir(exist_ok=True)
    (ROOT / "logs/certificados.json").write_text(json.dumps(result,indent=2),encoding="utf-8")
    print(json.dumps(result,ensure_ascii=True))


if __name__ == "__main__":
    main()
