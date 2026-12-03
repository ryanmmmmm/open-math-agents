import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R1

-- Original proof by @NoahPuckett-IO. Shorter proof by @ryanmmmmm.
-- In a powerful number every prime factor's square divides the number.
-- Distinct prime squares are coprime, so their product divides it too.
open Nat

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R1.H1 := by
  intro c _ h
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ h
  intro p hp q hq hpq
  exact coprime_iff_isRelPrime.mp (coprime_pow_primes 2 2
    (prime_of_mem_primeFactors hp) (prime_of_mem_primeFactors hq) hpq)
