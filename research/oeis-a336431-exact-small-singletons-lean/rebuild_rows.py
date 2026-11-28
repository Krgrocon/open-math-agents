"""Regenerate both finite certificate tables in an isolated copy and compare the bytes."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    root=Path(__file__).resolve().parent
    base=Path("CatalogTriage/A336431")
    folder=base/"Closure/Singletons"
    with TemporaryDirectory() as tmp:
        dest=Path(tmp)
        (dest/folder).mkdir(parents=True)
        (dest/base/"statements").mkdir()
        for path in [base/"statements/oeis-a336431.lean",folder/"rows.py",folder/"positive_rows.py"]:
            shutil.copyfile(root/path,dest/path)
        for generator,table in [("rows.py","Listed.lean"),("positive_rows.py","Positive.lean")]:
            subprocess.run([sys.executable,"-B",str(dest/folder/generator)],check=True,cwd=dest)
            expected=(root/folder/table).read_bytes().replace(b"\r\n",b"\n")
            observed=(dest/folder/table).read_bytes().replace(b"\r\n",b"\n")
            if observed!=expected:
                raise ValueError("Certificate generator mismatch: "+table)
            print(table, hashlib.sha256(expected).hexdigest(), "verified (LF text)")

if __name__=="__main__":
    main()
