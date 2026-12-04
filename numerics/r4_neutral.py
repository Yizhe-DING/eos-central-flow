"""R4-B3. Run true sliding GD to slow time 1/sqrt(epsilon) on five grids."""
import csv
from decimal import Decimal as D, getcontext
import io
import os
from pathlib import Path
import subprocess
import tempfile

from r3_action import integrate

HERE = Path(__file__).resolve().parent
getcontext().prec = 72


def run(exe, bits):
    raw = subprocess.check_output([exe, str(bits), "neutral"], text=True)
    records = {}
    for kind, seed, n, _, k, *vals in csv.reader(io.StringIO(raw)):
        records[kind, int(seed), int(n), int(k)] = tuple(map(D, vals))
    return records


def main():
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work)/"neutral"
        prefix = Path(os.environ.get("GMP_PREFIX", "/opt/homebrew/opt/gmp"))
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        "-isystem", str(prefix/"include"), "-L"+str(prefix/"lib"),
                        str(HERE/"r4_orbits.cpp"), "-lgmpxx", "-lgmp", "-o", str(exe)], check=True)
        low, high = (run(exe, bits) for bits in (192, 256))
    assert low.keys() == high.keys()
    change = max(abs(a-b) for key in high for a,b in zip(low[key], high[key]))
    with (HERE/"r4_neutral.csv").open("w") as stream:
        writer = csv.writer(stream)
        writer.writerow(["N", "E", "steps", "I_initial", "I_final", "sample_max_I",
                         "all_step_max_majorant", "max_nested_difference", "max_roundoff_change_inputs"])
        for n in (16,32,64,128,256):
            for seed in (0,1):
                areas, diffs = [], []
                for i in range(65):
                    vals = high["B3", seed, n, i*(n**3//64)]
                    info = integrate(vals, 72)
                    areas.append(info[0])
                    diffs.append(info[2])
                proxy = high["B3MAX", seed,n,n**3][0].sqrt()
                writer.writerow([n, "log(2)" if seed else "0", n**3, *map(str,
                    [areas[0],areas[-1],max(areas),proxy,max(diffs),change])])


if __name__ == "__main__":
    main()
