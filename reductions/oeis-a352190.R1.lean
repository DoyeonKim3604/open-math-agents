import OMAStatements.S_oeis_a352190

-- Reduction oeis-a352190.R1 of A352190: Indices of records in A352188.
-- Credit: @DoyeonKim3604

namespace OMA.R_oeis_a352190_R1
open OMA.S_oeis_a352190

/-- Every positive integer occurs. This is Sloane's first conjecture for A352187. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ∃ i : ℕ, 1 ≤ i ∧ seq i = m

/-- At the arrival of a prime, every smaller prime has already appeared. -/
def H2 : Prop := ∀ p q i : ℕ, p.Prime → q.Prime → p < q → 1 ≤ i → seq i = q →
    ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ seq j = p

/-- Whenever a composite arrives, a smaller prime is still missing from that prefix. -/
def H3 : Prop := ∀ i : ℕ, 1 ≤ i → 1 < seq i → ¬ (seq i).Prime →
    ∃ p : ℕ, p.Prime ∧ p < seq i ∧ ∀ j : ℕ, 1 ≤ j → j ≤ i → seq j ≠ p

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a352190.main := by
  intro covers primeOrder missingPrime
  have atPos (m : ℕ) (hm : 0 < m) : 1 ≤ pos m ∧ seq (pos m) = m :=
    Nat.sInf_mem (covers m hm)
  have least (m i : ℕ) (hi : 1 ≤ i) (h : seq i = m) : pos m ≤ i :=
    Nat.sInf_le (show i ∈ {j : ℕ | 1 ≤ j ∧ seq j = m} from ⟨hi, h⟩)
  have primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q) : pos p < pos q := by
    obtain ⟨j, hj, hjq, hjp⟩ := primeOrder p q (pos q) hp hq hlt
      (atPos q hq.pos).1 (atPos q hq.pos).2
    exact (least p j hj hjp).trans_lt hjq
  have composites (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) :
      ∃ p < n, p.Prime ∧ pos n < pos p := by
    obtain ⟨hi, hs⟩ := atPos n (by omega)
    obtain ⟨p, hp, hpn, hmissing⟩ :=
      missingPrime (pos n) hi (by rwa [hs]) (by rwa [hs])
    refine ⟨p, by simpa only [hs] using hpn, hp, lt_of_not_ge ?_⟩
    intro hle
    exact hmissing (pos p) (atPos p hp.pos).1 hle (atPos p hp.pos).2
  intro n hn
  constructor
  · intro hrecord
    by_cases he : n = 1
    · exact Or.inl he
    · right
      by_contra hc
      obtain ⟨p, hpn, hp, hnp⟩ := composites n (by omega) hc
      exact (Nat.not_lt_of_ge hnp.le) (hrecord p hp.pos hpn)
  · rintro (rfl | hp) m hm hmn
    · omega
    · by_cases he : m = 1
      · subst m
        have ho : seq 1 = 1 := rfl
        have hne : pos n ≠ 1 := by
          intro h
          have hx := (atPos n hp.pos).2
          rw [h, ho] at hx
          exact hp.ne_one hx.symm
        exact (least 1 1 le_rfl ho).trans_lt (by have := (atPos n hp.pos).1; omega)
      · by_cases hmp : m.Prime
        · exact primes m n hmp hp hmn
        · obtain ⟨p, hpm, hpr, hlate⟩ := composites m (by omega) hmp
          exact hlate.trans (primes p n hpr hp (hpm.trans hmn))

end OMA.R_oeis_a352190_R1
