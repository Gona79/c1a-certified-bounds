"""Contrasta todos los coeficientes superiores mediante cuatro NTT exactas."""
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path
from time import perf_counter

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
PRIMES = (998244353, 1004535809, 469762049, 167772161)


def transform(values, prime, inverse=False):
    n = len(values)
    indices = np.arange(n, dtype=np.int64)
    reversal = np.zeros(n, dtype=np.int64)
    for _ in range(n.bit_length()-1):
        reversal = (reversal << 1) | (indices & 1)
        indices >>= 1
    values = values[reversal].copy()
    size = 2
    while size <= n:
        root = pow(3, (prime-1)//size, prime)
        if inverse:
            root = pow(root, prime-2, prime)
        powers = np.empty(size//2, dtype=np.int64)
        powers[0] = 1
        for i in range(1, size//2):
            powers[i] = int(powers[i-1])*root % prime
        blocks = values.reshape(-1, size)
        left = blocks[:, :size//2].copy()
        right = blocks[:, size//2:]*powers % prime
        blocks[:, :size//2] = (left+right) % prime
        blocks[:, size//2:] = (left-right) % prime
        size *= 2
    if inverse:
        values = values*pow(n, prime-2, prime) % prime
    return values


def main():
    start = perf_counter()
    raw = (ROOT/'certificados/superior.bin').read_bytes()
    if len(raw) != 14*262144:
        raise ValueError("Longitud del testigo incorrecta")
    n = len(raw)//14
    weights = [int.from_bytes(raw[k:k+14], 'little') for k in range(0,len(raw),14)]
    size = 1 << (2*n-2).bit_length()
    bound = n*max(weights)**2
    if prod(PRIMES) <= bound:
        raise ValueError("El producto CRT no alcanza la cota de reconstrucción")
    packed = int.from_bytes(raw, 'little')
    square = memoryview((packed*packed).to_bytes((2*n-1)*14, 'little'))
    expected = [int.from_bytes(square[k:k+14], 'little') for k in range(0,len(square),14)]
    if max(expected) >= prod(PRIMES):
        raise ValueError("Los coeficientes de Kronecker exceden el intervalo CRT")
    results = []
    for prime in PRIMES:
        if any(prime%d==0 for d in range(2,isqrt(prime)+1)):
            raise ValueError("Módulo no primo")
        root = pow(3, (prime-1)//size, prime)
        if (prime-1)%size or pow(root,size,prime)!=1 or pow(root,size//2,prime)==1:
            raise ValueError("Raíz sin el orden requerido")
        data = np.zeros(size,dtype=np.int64)
        data[:n] = np.array([v%prime for v in weights],dtype=np.int64)
        frequencies = transform(data,prime)
        convolution = transform(frequencies*frequencies%prime,prime,True)
        residues = np.array([v%prime for v in expected],dtype=np.int64)
        if not np.array_equal(convolution[:2*n-1], residues) or int(convolution[-1])!=0:
            raise ValueError("Discrepancia entre NTT y Kronecker")
        results.append(prime)
        print('NTT correcta',prime,flush=True)
    # Los dos resultados pertenecen a [0, producto CRT). Su congruencia en
    # los cuatro módulos coprimos demuestra la igualdad de cada coeficiente.
    result = dict(estado='correcto',coeficientes=len(expected),modulos=results,
                  cota_reconstruccion=str(bound),producto_crt=str(prod(PRIMES)),
                  sha256=sha256(raw).hexdigest(),segundos=perf_counter()-start)
    (ROOT/'logs').mkdir(exist_ok=True)
    (ROOT/'logs/ntt.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
