# Replaying the finite lemmas

Use Lean 4.33.1 and the Mathlib environment in formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In that project, create the directory CatalogTriage/EventResearch/Next and copy the three supplied Lean files into it. Run the following from the project root.

~~~sh
lake env lean -o CatalogTriage/EventResearch/Next/NoCarryWords.olean CatalogTriage/EventResearch/Next/NoCarryWords.lean
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; exec lean -o CatalogTriage/EventResearch/Next/KummerDigits.olean CatalogTriage/EventResearch/Next/KummerDigits.lean'
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; exec lean CatalogTriage/EventResearch/Next/EndpointCount.lean'
~~~

The accompanying text supplies the analytic estimates. The Lean modules check the exact digit count, membership of carry-free residues, and the explicit endpoint count applied to the actual descending factorial and central binomial coefficient.
