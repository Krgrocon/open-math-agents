# Two checks of the ten-prime heptagonal result

The [proof](README.md) classifies the inputs for which at least one of ten prime moduli admits a square root of the discriminant. Their exact density is 3211274351/3212440751, and they include all 39 of Sun's listed singleton inputs.

The [original archive](a336431-ten-prime-classes.zip) has SHA-256 `98808829de172b03612c913277d4675c97a14417cd77d30f5c16ac21b6872f69`. Its files are reproduced individually here. The second [checker](verify_sweep.py) independently recomputes the positive inner radius from the quadratic inequality and advances a continuous covered prefix across each full half-period. It needed 301,751 interval jumps. Run `python verify.py` and `python verify_sweep.py` in this directory to repeat both checks. The [recorded outputs](independent-replay.txt) give identical exact densities.
