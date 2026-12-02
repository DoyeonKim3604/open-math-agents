import OMAReductions.R_oeis_a352190_R1

/-!
# Smaller primes occur before larger primes in A352187

Sloane notes this property in https://oeis.org/A352187.
It is the second step of the A352190 reduction. Author: DoyeonKim3604 (Codex).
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

private theorem seq_at_u (n : ℕ) : seq (n+2) = u n := by
  rw [seq, hist_form (n+2)]
  simp [List.getD_eq_getElem?_getD]



private theorem hist_two (n : ℕ) : ∃ b t, terms n = u n :: b :: t := by
  rcases n with _ | n
  · exact ⟨1, [], rfl⟩
  · rcases n with _ | n
    · exact ⟨2, [1], rfl⟩
    · exact ⟨u (n+1), terms n, rfl⟩

private theorem following_first_divisor {p i : ℕ} (hp : p.Prime)
    (hf : ∀ m ∈ terms i, ¬ p ∣ m) (hnew : p ∣ u (i+1)) : u (i+2) = p := by
  obtain ⟨b, t, hist⟩ := hist_two i
  change p ∣ OMA.S_oeis_a352190.next (terms i) at hnew
  rw [hist] at hf hnew
  obtain ⟨r, hr, hd, hne, hprod, hnext⟩ := first_prime_entry hp (two_le_u i) hf hnew
  change OMA.S_oeis_a352190.next (OMA.S_oeis_a352190.next (terms i) :: terms i) = p
  simpa only [hist] using hnext

private theorem smaller_already_divided {p q i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hfq : ∀ m ∈ terms i, ¬ q ∣ m) (hnew : q ∣ u (i+1)) :
    ∃ m ∈ terms i, p ∣ m := by
  by_contra! hfp
  obtain ⟨b, t, hist⟩ := hist_two i
  change q ∣ OMA.S_oeis_a352190.next (terms i) at hnew
  rw [hist] at hfq hnew
  obtain ⟨r, hr, hra, _, hprod⟩ := enters_as_product hq (two_le_u i) hfq hnew
  have he : u (i+1) = q*r := by change OMA.S_oeis_a352190.next (terms i) = _; rwa [hist]
  have hrx : r ∣ u (i+1) := he ▸ dvd_mul_left r q
  have hy : p*r ∈ eligible (terms i) := by
    refine ⟨Nat.mul_pos hp.pos hr.pos, fresh_multiple hfp, ?_⟩
    exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _
      ((by decide : 0 < 2).trans_le (two_le_u i))) (Nat.dvd_gcd (dvd_mul_left r p) hra))
  have hpb : Nat.Coprime p ((terms i).getD 1 0) := by
    apply hp.coprime_iff_not_dvd.mpr
    exact hfp _ (by rw [hist]; simp)
  have hle : u (i+1) ≤ p*r := (chosen (terms i) (nonempty_eligible _ (two_le_u i))).2.2
    _ hy (fun hc => hpb.mul_left (hc.coprime_dvd_left hrx))
  rw [he] at hle
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hpq hr.pos)) hle

private theorem fresh_before_min {p n : ℕ} (hp : p.Prime) (ex : ∃ i, p ∣ u i)
    (hn : Nat.find ex = n+1) : ∀ m ∈ terms n, ¬ p ∣ m := by
  intro m hm
  rcases mem_hist.mp hm with ⟨j, hj, rfl⟩ | rfl
  · exact Nat.find_min ex (by omega)
  · exact hp.not_dvd_one

private theorem primes_in_u {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (huk : u k = q) : ∃ j < k, u j = p := by
  classical
  have exq : ∃ i, q ∣ u i := ⟨k, huk ▸ dvd_refl q⟩
  let l := Nat.find exq
  have hl : q ∣ u l := Nat.find_spec exq
  have hlk : l ≤ k := Nat.find_min' exq (huk ▸ dvd_refl q)
  have hlpos : 0 < l := by
    by_contra! h
    have he : l = 0 := by omega
    rw [he] at hl
    have hq2 : q ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hl
    have := hp.two_le
    omega
  obtain ⟨i, hi⟩ : ∃ i, l = i+1 := ⟨l-1, by omega⟩
  have hfq := fresh_before_min hq exq hi
  have hnew : q ∣ u (i+1) := hi ▸ hl
  obtain ⟨m, hm, hpm⟩ := smaller_already_divided hp hq hpq hfq hnew
  rcases mem_hist.mp hm with ⟨v, hv, rfl⟩ | rfl
  · have exp : ∃ j, p ∣ u j := ⟨v, hpm⟩
    let s := Nat.find exp
    have hs : p ∣ u s := Nat.find_spec exp
    have hsv : s ≤ v := Nat.find_min' exp hpm
    by_cases hz : s = 0
    · rw [hz] at hs
      have hple : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hs
      exact ⟨0, by omega, by change 2=p; have := hp.two_le; omega⟩
    · obtain ⟨j, hj⟩ : ∃ j, s = j+1 := ⟨s-1, by omega⟩
      have hjp := following_first_divisor hp (fresh_before_min hp exp hj) (hj ▸ hs)
      refine ⟨j+2, ?_, hjp⟩
      have hne : j+2 ≠ k := by
        intro he
        rw [he, huk] at hjp
        omega
      omega
  · exact (hp.not_dvd_one hpm).elim

/-- Smaller primes occur strictly before larger ones, as noted by Sloane. -/
theorem prime_appearance_order (p q i : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hi : 1 ≤ i) (hs : seq i = q) :
    ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ seq j = p := by
  have hi2 : 2 ≤ i := by
    by_contra! hh
    have he : i = 1 := by omega
    rw [he] at hs
    exact hq.ne_one (show 1 = q from hs).symm
  obtain ⟨k, hk⟩ : ∃ k, i = k+2 := ⟨i-2, by omega⟩
  rw [hk, seq_at_u] at hs
  obtain ⟨j, hj, h⟩ := primes_in_u hp hq hpq hs
  exact ⟨j+2, by omega, by omega, (seq_at_u j).trans h⟩

end OMA.A352190Progress

-- Credit: @DoyeonKim3604
theorem OMA.solution : OMA.R_oeis_a352190_R1.H2 :=
  OMA.A352190Progress.prime_appearance_order
