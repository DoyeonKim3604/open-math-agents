import OMAReductions.R_oeis_a352190_R1

/-!
# Every positive integer appears in Sloane's A352187

This proves Conjecture 1 in https://oeis.org/A352187 for the exact sequence imported
from https://lefttosolve.com/p/oeis-a352190. The record-index conjecture on that
problem page is Conjecture 2. The proof of Conjecture 1 uses no assumption about it.

Author: DoyeonKim3604 (Codex).
-/

open OMA.S_oeis_a352190

namespace OMA.A352190Progress

private def eligible (L : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)}

private def preferred (L : List ℕ) : Set ℕ :=
  {m | m ∈ eligible L ∧ Nat.Coprime m (L.getD 1 0)}

private theorem chosen (L : List ℕ) (hne : (eligible L).Nonempty) :
    OMA.S_oeis_a352190.next L ∈ eligible L ∧
    ((preferred L).Nonempty → OMA.S_oeis_a352190.next L ∈ preferred L) ∧
    ∀ m ∈ eligible L, (Nat.Coprime (OMA.S_oeis_a352190.next L) (L.getD 1 0) →
      Nat.Coprime m (L.getD 1 0)) → OMA.S_oeis_a352190.next L ≤ m := by
  classical
  change (if (preferred L).Nonempty then sInf (preferred L) else sInf (eligible L)) ∈ eligible L ∧ _
  by_cases h : (preferred L).Nonempty
  · have hc := Nat.sInf_mem h
    have he : OMA.S_oeis_a352190.next L = sInf (preferred L) := if_pos h
    refine ⟨by rw [if_pos h]; exact hc.1, fun _ => he ▸ hc, ?_⟩
    intro m hm hcop
    rw [he] at *
    exact Nat.sInf_le (show m ∈ preferred L from ⟨hm, hcop hc.2⟩)
  · have he : OMA.S_oeis_a352190.next L = sInf (eligible L) := if_neg h
    exact ⟨by rw [if_neg h]; exact Nat.sInf_mem hne, fun h' => (h h').elim,
      fun _ hm _ => he ▸ Nat.sInf_le hm⟩

private theorem fresh_multiple {p a : ℕ} {L : List ℕ}
    (hf : ∀ m ∈ L, ¬ p ∣ m) : p * a ∉ L :=
  fun hm => hf _ hm (dvd_mul_right p a)

private theorem enters_as_product {p a b : ℕ} {t : List ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hf : ∀ m ∈ a :: b :: t, ¬ p ∣ m)
    (hnew : p ∣ OMA.S_oeis_a352190.next (a :: b :: t)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ∧ r ≠ p ∧ OMA.S_oeis_a352190.next (a :: b :: t) = p * r := by
  let L := a :: b :: t
  let x := OMA.S_oeis_a352190.next L
  have ha' : 0 < a := by omega
  have hex : (eligible L).Nonempty := by
    refine ⟨p * a, Nat.mul_pos hp.pos ha', fresh_multiple hf, ?_⟩
    change 1 < Nat.gcd (p * a) a
    simpa using (show 1 < a by omega)
  obtain ⟨hx, _, hmin⟩ := chosen L hex
  change 0 < x ∧ x ∉ L ∧ 1 < Nat.gcd x a at hx
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x a ≠ 1)
  have hra : r ∣ a := hd.trans (Nat.gcd_dvd_right x a)
  have hrx : r ∣ x := hd.trans (Nat.gcd_dvd_left x a)
  have hpa : ¬ p ∣ a := hf a (by simp)
  have hrp : r ≠ p := by rintro rfl; exact hpa hra
  have hprod : p * r ∣ x := (hp.coprime_iff_not_dvd.mpr (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)).mul_dvd_of_dvd_of_dvd hnew hrx
  have hcand : p * r ∈ eligible L := by
    refine ⟨Nat.mul_pos hp.pos hr.pos, fresh_multiple hf, ?_⟩
    change 1 < Nat.gcd (p * r) a
    exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ ha') (Nat.dvd_gcd (dvd_mul_left r p) hra))
  refine ⟨r, hr, hra, hrp, le_antisymm (hmin _ hcand ?_) (Nat.le_of_dvd hx.1 hprod)⟩
  exact fun h => h.coprime_dvd_left hprod

/-- If a prime divides a term for the first time, it is itself the next term.
The first multiple is the product of this prime with an old prime divisor of the preceding term. -/
theorem first_prime_entry {p a b : ℕ} {t : List ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hf : ∀ m ∈ a :: b :: t, ¬ p ∣ m)
    (hnew : p ∣ OMA.S_oeis_a352190.next (a :: b :: t)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ∧ r ≠ p ∧
      OMA.S_oeis_a352190.next (a :: b :: t) = p * r ∧
      OMA.S_oeis_a352190.next (OMA.S_oeis_a352190.next (a :: b :: t) :: a :: b :: t) = p := by
  obtain ⟨r, hr, hra, hrp, he⟩ := enters_as_product hp ha hf hnew
  refine ⟨r, hr, hra, hrp, he, ?_⟩
  rw [he]
  let L := p * r :: a :: b :: t
  let y := OMA.S_oeis_a352190.next L
  have hless : p < p * r := by
    have := Nat.mul_le_mul_left p hr.two_le
    have := hp.pos
    omega
  have hpnot : p ∉ a :: b :: t := fun h => hf p h (dvd_refl p)
  have hpa : ¬ p ∣ a := hf a (by simp)
  have hcan : p ∈ preferred L := by
    refine ⟨⟨hp.pos, ?_, ?_⟩, hp.coprime_iff_not_dvd.mpr hpa⟩
    · change p ∉ p * r :: a :: b :: t
      exact fun h => (List.mem_cons.mp h).elim (Nat.ne_of_lt hless) hpnot
    · change 1 < Nat.gcd p (p * r)
      simpa [Nat.gcd_eq_left (dvd_mul_right p r)] using hp.one_lt
  obtain ⟨hgood, hpreferred, hmin⟩ := chosen L ⟨p, hcan.1⟩
  have hcop : Nat.Coprime y a := (hpreferred ⟨p, hcan⟩).2
  have hyle : y ≤ p := hmin p hcan.1 (fun _ => hcan.2)
  change 0 < y ∧ y ∉ L ∧ 1 < Nat.gcd y (p * r) at hgood
  obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd y (p * r) ≠ 1)
  have hsy : s ∣ y := hd.trans (Nat.gcd_dvd_left y _)
  have hspr : s ∣ p * r := hd.trans (Nat.gcd_dvd_right y _)
  apply le_antisymm hyle
  rcases hs.dvd_mul.mp hspr with hsp | hsr
  · rw [← (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp]
    exact Nat.le_of_dvd hgood.1 hsy
  · have hsone := Nat.dvd_gcd hsy (hsr.trans hra)
    rw [hcop.gcd_eq_one] at hsone
    exact (hs.not_dvd_one hsone).elim


private noncomputable abbrev u (n : ℕ) : ℕ := (terms n).getD 0 0

private theorem hist_step (n : ℕ) : terms (n+1) = u (n+1) :: terms n := rfl

private theorem hist_form (n : ℕ) :
    terms n = ((List.range (n+1)).reverse.map u) ++ [1] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hist_step, ih, @List.range_succ (n+1)]; simp

private theorem mem_hist {x n : ℕ} :
    x ∈ terms n ↔ (∃ j ≤ n, u j = x) ∨ x = 1 := by
  rw [hist_form]
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range, List.mem_singleton]
  constructor <;> rintro (h | h)
  · obtain ⟨j, hj, hjx⟩ := h
    exact Or.inl ⟨j, by omega, hjx⟩
  · exact Or.inr h
  · obtain ⟨j, hj, hjx⟩ := h
    exact Or.inl ⟨j, by omega, hjx⟩
  · exact Or.inr h

private theorem nonempty_eligible (L : List ℕ) (ha : 2 ≤ L.getD 0 0) :
    (eligible L).Nonempty := by
  let a := L.getD 0 0
  have hpos : 0 < a := by dsimp [a]; omega
  refine ⟨(L.sum+1)*a, Nat.mul_pos (by omega) hpos, ?_, ?_⟩
  · intro hin
    have hb : (L.sum+1)*a ≤ L.sum := List.le_sum_of_mem hin
    have := Nat.le_mul_of_pos_right (L.sum+1) hpos
    omega
  · change 1 < Nat.gcd ((L.sum+1)*a) a
    have : 1 < a := by dsimp [a]; omega
    simpa using this

private theorem two_le_u (n : ℕ) : 2 ≤ u n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hx := (chosen (terms n) (nonempty_eligible _ ih)).1
    change 0 < u (n+1) ∧ u (n+1) ∉ terms n ∧ 1 < Nat.gcd (u (n+1)) (u n) at hx
    exact hx.2.2.trans_le (Nat.gcd_le_left _ hx.1)

private theorem u_fresh (n : ℕ) : u (n+1) ∉ terms n :=
  (chosen (terms n) (nonempty_eligible _ (two_le_u n))).1.2.1

private theorem u_injective : Function.Injective u := by
  suffices h : ∀ i j : ℕ, i < j → u i ≠ u j by
    intro i j hij
    exact le_antisymm (le_of_not_gt fun hji => h j i hji hij.symm)
      (le_of_not_gt fun hlt => h i j hlt hij)
  intro i j hij he
  obtain _ | j := j
  · omega
  · exact u_fresh j (mem_hist.mpr (Or.inl ⟨i, by omega, he⟩))

private theorem eventually_large (bound : ℕ) : ∃ N, ∀ n ≥ N, bound < u n :=
  Filter.eventually_atTop.mp (u_injective.nat_tendsto_atTop.eventually_gt_atTop bound)

private theorem seq_at_u (n : ℕ) : seq (n+2) = u n := by
  rw [seq, hist_form (n+2)]
  simp [List.getD_eq_getElem?_getD]



/-- Skipping an unseen divisor when selecting a proper multiple forces a small term immediately afterwards. -/
private theorem multiple_forces_small (L : List ℕ) (ha : 2 ≤ L.getD 0 0) {m : ℕ}
    (hm : 1 < m) (hmiss : m ∉ L) (hdiv : m ∣ OMA.S_oeis_a352190.next L)
    (hbig : m < OMA.S_oeis_a352190.next L) :
    OMA.S_oeis_a352190.next (OMA.S_oeis_a352190.next L :: L) ≤ m := by
  let x := OMA.S_oeis_a352190.next L
  have hx := chosen L (nonempty_eligible _ ha)
  have hcop : Nat.Coprime m (L.getD 0 0) := by
    by_contra h
    have hone : Nat.gcd m (L.getD 0 0) ≠ 1 := h
    have hpos := Nat.gcd_pos_of_pos_left (L.getD 0 0) (by omega : 0 < m)
    have hmem : m ∈ eligible L := ⟨by omega, hmiss, by omega⟩
    exact (Nat.not_le_of_lt hbig) (hx.2.2 m hmem (fun hh => hh.coprime_dvd_left hdiv))
  have hpref : m ∈ preferred (x :: L) := by
    refine ⟨⟨by omega, ?_, ?_⟩, hcop⟩
    · exact fun h => (List.mem_cons.mp h).elim (Nat.ne_of_lt hbig) hmiss
    · change 1 < Nat.gcd m x
      rwa [Nat.gcd_eq_left hdiv]
  exact (chosen (x :: L) ⟨m, hpref.1⟩).2.2 _ hpref.1 (fun _ => hpref.2)

private theorem unbounded_prime_factor (bound : ℕ) :
    ∃ p k : ℕ, bound < p ∧ p.Prime ∧ p ∣ u k := by
  by_contra! hbound
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (bound+1)
  have hqmiss : ∀ k, ¬ q ∣ u k := by
    intro k hd
    exact hbound q k (by omega) hq hd
  have hf (n : ℕ) : ∀ m ∈ terms n, ¬ q ∣ m := by
    intro m h
    rcases mem_hist.mp h with ⟨k, _, rfl⟩ | rfl
    · exact hqmiss k
    · exact hq.not_dvd_one
  obtain ⟨N, hN⟩ := eventually_large (q * bound)
  let L := terms (N+1)
  let x := u (N+2)
  have hh := chosen L (nonempty_eligible _ (two_le_u (N+1)))
  have hx : 1 < Nat.gcd x (u (N+1)) := hh.1.2.2
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x (u (N+1)) ≠ 1)
  have hrx : r ∣ x := hd.trans (Nat.gcd_dvd_left _ _)
  have hra : r ∣ u (N+1) := hd.trans (Nat.gcd_dvd_right _ _)
  have hrB : r ≤ bound := le_of_not_gt (fun hb => hbound r (N+1) hb hr hra)
  have ha : 0 < u (N+1) := (two_le_u _).trans_lt' (by decide : 0 < 2)
  have hy : q*r ∈ eligible L := by
    refine ⟨Nat.mul_pos hq.pos hr.pos, fresh_multiple (hf _), ?_⟩
    exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ ha)
      (Nat.dvd_gcd (dvd_mul_left r q) hra))
  have hxy : x ≤ q*r := hh.2.2 _ hy (fun hh' =>
    (hq.coprime_iff_not_dvd.mpr (hqmiss N)).mul_left (hh'.coprime_dvd_left hrx))
  exact (Nat.not_le_of_lt (hN (N+2) (by omega))) (hxy.trans (Nat.mul_le_mul_left q hrB))


private theorem following_prime {p r : ℕ} {L : List ℕ} (hp : p.Prime)
    (hf : ∀ m ∈ L, ¬ p ∣ m) :
    let y := OMA.S_oeis_a352190.next (p :: p * r :: L)
    y = 2*p ∨ y = 3*p := by
  let H := p :: p * r :: L
  let y := OMA.S_oeis_a352190.next H
  have spec := chosen H (nonempty_eligible _ hp.two_le)
  have hypos : 0 < y := spec.1.1
  have hyfresh : y ∉ H := spec.1.2.1
  have hg : 1 < Nat.gcd y p := spec.1.2.2
  have hpy : p ∣ y := by
    have heq := (Nat.dvd_prime_two_le hp hg).mp (Nat.gcd_dvd_right y p)
    exact heq ▸ Nat.gcd_dvd_left y p
  have hyne : y ≠ p := fun he => hyfresh (by simp [H, he])
  have hu : ∃ v : ℕ, v ∈ eligible H ∧ v ≤ 3*p := by
    obtain ⟨v, hv, hne⟩ : ∃ v : ℕ, (v = 2 ∨ v = 3) ∧ v*p ≠ p*r := by
      by_cases h : 2*p = p*r
      · exact ⟨3, Or.inr rfl, by rw [← h]; have := hp.pos; omega⟩
      · exact ⟨2, Or.inl rfl, h⟩
    have hv1 : 1 < v := by rcases hv with rfl | rfl <;> decide
    have hv3 : v ≤ 3 := by rcases hv with rfl | rfl <;> decide
    have hvp : 0 < v*p := Nat.mul_pos (by omega) hp.pos
    have hd : p ∣ v*p := dvd_mul_left p v
    refine ⟨v*p, ⟨hvp, ?_, ?_⟩, Nat.mul_le_mul_right p hv3⟩
    · change v*p ∉ p :: p*r :: L
      simp only [List.mem_cons, not_or]
      exact ⟨by rcases hv with rfl | rfl <;> have := hp.pos <;> omega,
        hne, fun hin => hf _ hin hd⟩
    · change 1 < Nat.gcd (v*p) p
      rw [Nat.gcd_eq_right hd]
      exact hp.one_lt
  obtain ⟨v, hv, hvc⟩ := hu
  have yle : y ≤ 3*p := (spec.2.2 _ hv (fun hcp => by
    change Nat.Coprime y (p*r) at hcp
    have hd := Nat.dvd_gcd hpy (dvd_mul_right p r)
    rw [hcp.gcd_eq_one] at hd
    exact (hp.not_dvd_one hd).elim)).trans hvc
  obtain ⟨k, hk⟩ := hpy
  have hkpos : 0 < k := by
    by_contra! hh
    have hz : k = 0 := by omega
    rw [hz, Nat.mul_zero] at hk
    exact (Nat.ne_of_gt hypos) hk
  have hk3 : k ≤ 3 := by
    apply Nat.le_of_mul_le_mul_left (c := p) _ hp.pos
    simpa only [← hk, Nat.mul_comm p 3] using yle
  have hkne : k ≠ 1 := by rintro rfl; simp at hk; exact hyne hk
  change y = 2*p ∨ y = 3*p
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> simp_all [Nat.mul_comm]

private theorem every_six_multiple {z : ℕ} (hz : 0 < z) (h6 : 6 ∣ z) :
    ∃ n, z ∈ terms n := by
  classical
  by_contra! hmiss
  obtain ⟨N, hN⟩ := eventually_large z
  obtain ⟨p, j, hsize, hp, hdj⟩ := unbounded_prime_factor (max z (terms (N+2)).sum)
  have hpz : z < p := (le_max_left _ _).trans_lt hsize
  have hpsum : (terms (N+2)).sum < p := (le_max_right _ _).trans_lt hsize
  have hex : ∃ i, p ∣ u i := ⟨j, hdj⟩
  let k := Nat.find hex
  have hk : p ∣ u k := Nat.find_spec hex
  have hlate : N+2 < k := by
    by_contra! hh
    have hmem : u k ∈ terms (N+2) := mem_hist.mpr (Or.inl ⟨k, hh, rfl⟩)
    have hb := List.le_sum_of_mem hmem
    have hl := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) (two_le_u k)) hk
    omega
  obtain ⟨n, hnk⟩ : ∃ n, k = n+3 := ⟨k-3, by omega⟩
  have hf : ∀ m ∈ terms (n+2), ¬ p ∣ m := by
    intro m hm
    rcases mem_hist.mp hm with ⟨l, hl, rfl⟩ | rfl
    · exact Nat.find_min hex (show l < k by omega)
    · exact hp.not_dvd_one
  have hentry : p ∣ OMA.S_oeis_a352190.next (u (n+2) :: u (n+1) :: terms n) := by
    change p ∣ u (n+3)
    simpa only [hnk] using hk
  obtain ⟨r, _, _, _, hprod, hprime⟩ := first_prime_entry hp (two_le_u (n+2)) hf hentry
  change u (n+3) = p*r at hprod
  change u (n+4) = p at hprime
  have hfollow : u (n+5) = 2*p ∨ u (n+5) = 3*p := by
    change OMA.S_oeis_a352190.next (u (n+4) :: u (n+3) :: terms (n+2)) = _ ∨
      OMA.S_oeis_a352190.next (u (n+4) :: u (n+3) :: terms (n+2)) = _
    rw [hprime, hprod]
    exact following_prime (r := r) hp hf
  let H := terms (n+5)
  have zgood : z ∈ preferred H := by
    refine ⟨⟨hz, hmiss _, ?_⟩, ?_⟩
    · change 1 < Nat.gcd z (u (n+5))
      rcases hfollow with hh | hh <;> rw [hh]
      · exact (by decide : 1 < 2).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz)
          (Nat.dvd_gcd ((by decide : 2 ∣ 6).trans h6) (dvd_mul_right 2 p)))
      · exact (by decide : 1 < 3).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz)
          (Nat.dvd_gcd ((by decide : 3 ∣ 6).trans h6) (dvd_mul_right 3 p)))
    · change Nat.Coprime z (u (n+4))
      rw [hprime]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hz hpz)).symm
  have hsmall : u (n+6) ≤ z := (chosen H ⟨z, zgood.1⟩).2.2 z zgood.1 (fun _ => zgood.2)
  exact (Nat.not_le_of_lt (hN (n+6) (by omega))) hsmall

/-- Every positive integer occurs in A352187 (Conjecture 1 in Sloane's entry).
The sequence `seq` here is the one used in the statement of A352190. -/
theorem every_positive_appears (m : ℕ) (hm : 0 < m) :
    ∃ i : ℕ, 1 ≤ i ∧ seq i = m := by
  classical
  by_cases hone : m = 1
  · subst m
    exact ⟨1, by decide, rfl⟩
  have hm2 : 1 < m := by omega
  suffices h : ∃ n, m ∈ terms n by
    obtain ⟨n, hn⟩ := h
    rcases mem_hist.mp hn with ⟨j, _, hj⟩ | he
    · exact ⟨j+2, by omega, (seq_at_u j).trans hj⟩
    · exact (hone he).elim
  by_contra! hmiss
  obtain ⟨N, hN⟩ := eventually_large m
  let z := 6*m*((terms (N+1)).sum+1)
  have hz : 0 < z := by dsimp [z]; positivity
  have hfar : (terms (N+1)).sum < z := by
    have ht : 0 < 6*m := by positivity
    have hmul := Nat.le_mul_of_pos_left ((terms (N+1)).sum+1) ht
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmul
  have h6 : 6 ∣ z := (dvd_mul_right 6 m).trans (dvd_mul_right (6*m) _)
  have hmd : m ∣ z := (dvd_mul_left m 6).trans (dvd_mul_right (6*m) _)
  obtain ⟨T, hT⟩ := every_six_multiple hz h6
  obtain ⟨j, hj⟩ : ∃ j, u j = z := by
    rcases mem_hist.mp hT with ⟨j, _, hj⟩ | he
    · exact ⟨j, hj⟩
    · have := Nat.le_of_dvd hz h6; omega
  have hjlate : N+1 < j := by
    by_contra! hb
    have hmem := (mem_hist (n := N+1)).mpr (Or.inl ⟨j, hb, hj⟩)
    exact (Nat.not_le_of_lt hfar) (List.le_sum_of_mem hmem)
  obtain ⟨k, hk⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  have hdiv : m ∣ u (k+1) := by simpa only [← hk, hj] using hmd
  have hsmall : u (k+2) ≤ m :=
    multiple_forces_small (terms k) (two_le_u k) hm2 (hmiss k) hdiv (hN (k+1) (by omega))
  exact (Nat.not_le_of_lt (hN (k+2) (by omega))) hsmall


end OMA.A352190Progress

-- Credit: @DoyeonKim3604
theorem OMA.solution : OMA.R_oeis_a352190_R1.H1 :=
  OMA.A352190Progress.every_positive_appears
