import Mathlib

/-!
A sufficient condition for a maximum-total move, for the game at
https://mathoverflow.net/questions/423115
The application to partial drafts does not assume that all items are used.
This is an independent local verification. It is not a complexity theorem.
-/
namespace Draft423115
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- True is a maximizing Alice move and false a minimizing Bob move.
    Only nonempty pools are used on actual turns. -/
def value (a b : ι → ℚ) : List Bool → Finset ι → ℚ
  | [], _ => 0
  | true :: w, P => if h : P.Nonempty then
      P.sup' h (fun x => a x + value a b w (P.erase x)) else 0
  | false :: w, P => if h : P.Nonempty then
      P.inf' h (fun x => -b x + value a b w (P.erase x)) else 0

private theorem remove_card (P : Finset ι) (x : ι) (p : ι → Prop) [DecidablePred p]
    (hx : x ∈ P) (hp : p x) :
    ((P.erase x).filter p).card < (P.filter p).card := by
  apply card_lt_card
  rw [ssubset_iff_of_subset (filter_subset_filter p (erase_subset x P))]
  exact ⟨x, mem_filter.mpr ⟨hx,hp⟩, fun h => notMem_erase x P (mem_filter.mp h).1⟩

private theorem erase_swap {R : Finset ι} {x i : ι} (hi : i ∉ R) (hx : x ∈ R) :
    (insert i R).erase x = insert i (R.erase x) := by
  have h : i ≠ x := by rintro rfl; contradiction
  ext y
  simp only [mem_erase, mem_insert]
  grind

variable (a b : ι → ℚ)

theorem exchange (M z : ℚ) (hc : ∀ t, a t + b t ≤ M)
    (w : List Bool) (R : Finset ι) (i j : ι) (hi : i ∉ R) (hj : j ∉ R)
    (ha : z < a i → ((insert i R).filter fun x => z < a x).card ≤ w.count true)
    (hb : M-z < b j → ((insert j R).filter fun x => M-z < b x).card ≤ w.count false) :
    a i + b j - M + value a b w (insert j R) ≤ value a b w (insert i R) := by
  induction w generalizing R i j with
  | nil =>
    have A : a i ≤ z := by
      by_contra! h
      have hs := ha h
      have hl : 0 < ((insert i R : Finset ι).filter fun x => z < a x).card :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_insert_self _ _, h⟩⟩
      exact (not_lt_of_ge hs) hl
    have B : b j ≤ M-z := by
      by_contra! h
      have hs := hb h
      have hl : 0 < ((insert j R : Finset ι).filter fun x => M-z < b x).card :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_insert_self _ _, h⟩⟩
      exact (not_lt_of_ge hs) hl
    simp only [value]
    linarith
  | cons t w ih =>
    have I : (insert i R : Finset ι).Nonempty := ⟨i,mem_insert_self _ _⟩
    have J : (insert j R : Finset ι).Nonempty := ⟨j,mem_insert_self _ _⟩
    cases t with
    | true =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at ha hb
      rw [value, value, dif_pos J, dif_pos I]
      obtain ⟨x,hx,eq⟩ := exists_mem_eq_sup' J
        (fun x => a x + value a b w ((insert j R : Finset ι).erase x))
      rw [eq]
      rcases mem_insert.mp hx with rfl|hxR
      · apply le_trans _ (le_sup' (fun x => a x + value a b w ((insert i R : Finset ι).erase x))
          (mem_insert_self i R))
        rw [erase_insert hi, erase_insert hj]
        linarith [hc x]
      have hi' := notMem_mono (erase_subset x R) hi
      have hj' := notMem_mono (erase_subset x R) hj
      have B : M-z < b j → ((insert j (R.erase x) : Finset ι).filter
          fun y => M-z < b y).card ≤ w.count false := by
        intro h
        exact le_trans (card_le_card (filter_subset_filter _
          (insert_subset_insert _ (erase_subset x R)))) (hb h)
      rw [erase_swap hj hxR]
      by_cases h : z < a i → z < a x
      · apply le_trans _ (le_sup' (fun x => a x + value a b w ((insert i R : Finset ι).erase x))
          (mem_insert_of_mem hxR))
        have A : z < a i → ((insert i (R.erase x) : Finset ι).filter
            fun y => z < a y).card ≤ w.count true := by
          intro h'
          rw [← erase_swap hi hxR]
          exact Nat.le_of_lt_succ ((remove_card _ x (fun y => z < a y)
            (mem_insert_of_mem hxR) (h h')).trans_le (ha h'))
        rw [erase_swap hi hxR]
        linarith [ih _ _ _ hi' hj' A B]
      · push Not at h
        apply le_trans _ (le_sup' (fun x => a x + value a b w ((insert i R : Finset ι).erase x))
          (mem_insert_self i R))
        rw [erase_insert hi]
        have H := ih _ x j (notMem_erase x R) hj' (fun h' => (h.2.not_gt h').elim) B
        rw [insert_erase hxR] at H
        linarith
    | false =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at ha hb
      rw [value, value, dif_pos J, dif_pos I]
      obtain ⟨x,hx,eq⟩ := exists_mem_eq_inf' I
        (fun x => -b x + value a b w ((insert i R : Finset ι).erase x))
      rw [eq]
      rcases mem_insert.mp hx with rfl|hxR
      · apply le_trans (add_le_add_right (inf'_le
          (fun x => -b x + value a b w ((insert j R : Finset ι).erase x)) (mem_insert_self j R)) _) _
        rw [erase_insert hi, erase_insert hj]
        linarith [hc x]
      have hi' := notMem_mono (erase_subset x R) hi
      have hj' := notMem_mono (erase_subset x R) hj
      have A : z < a i → ((insert i (R.erase x) : Finset ι).filter
          fun y => z < a y).card ≤ w.count true := by
        intro h
        exact le_trans (card_le_card (filter_subset_filter _
          (insert_subset_insert _ (erase_subset x R)))) (ha h)
      rw [erase_swap hi hxR]
      by_cases h : M-z < b j → M-z < b x
      · apply le_trans (add_le_add_right (inf'_le
          (fun x => -b x + value a b w ((insert j R : Finset ι).erase x)) (mem_insert_of_mem hxR)) _) _
        have B : M-z < b j → ((insert j (R.erase x) : Finset ι).filter
            fun y => M-z < b y).card ≤ w.count false := by
          intro h'
          rw [← erase_swap hj hxR]
          exact Nat.le_of_lt_succ ((remove_card _ x (fun y => M-z < b y)
            (mem_insert_of_mem hxR) (h h')).trans_le (hb h'))
        rw [erase_swap hj hxR]
        linarith [ih _ _ _ hi' hj' A B]
      · push Not at h
        apply le_trans (add_le_add_right (inf'_le
          (fun x => -b x + value a b w ((insert j R : Finset ι).erase x)) (mem_insert_self j R)) _) _
        rw [erase_insert hj]
        have H := ih _ i x hi' (notMem_erase x R) A (fun h' => (h.2.not_gt h').elim)
        rw [insert_erase hxR] at H
        linarith

/-- Compare any two openings. The two rank conditions count only strict inequalities. -/
theorem compare_openings (M z : ℚ) (hc : ∀ t, a t + b t ≤ M)
    (w : List Bool) (P : Finset ι) (i j : ι) (hi : i ∈ P) (hj : j ∈ P)
    (ha : z < a i → (P.filter fun x => z < a x).card ≤ w.count true)
    (hb : M-z < b j → (P.filter fun x => M-z < b x).card ≤ w.count false) :
    a i + value a b w (P.erase i) ≤ M + (-b j + value a b w (P.erase j)) := by
  by_cases h : i = j
  · subst j
    linarith [hc i]
  let R := (P.erase i).erase j
  have I : insert i R = P.erase j := by
    unfold R
    rw [erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨h,hi⟩)
  have J : insert j R = P.erase i := insert_erase (mem_erase.mpr ⟨Ne.symm h,hj⟩)
  have hi' : i ∉ R := notMem_mono (erase_subset j _) (notMem_erase i P)
  have hj' : j ∉ R := notMem_erase j _
  have H := exchange a b M z hc w R i j hi' hj'
    (fun e => by rw [I]; exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) (ha e))
    (fun e => by rw [J]; exact le_trans (card_le_card (filter_subset_filter _ (erase_subset _ _))) (hb e))
  rw [I,J] at H
  linarith

/-- If M bounds the totals and z, M−z bound the relevant order
statistics, then M bounds the initial advantage of an Alice turn. -/
theorem gap_upper (M z : ℚ) (hc : ∀ t, a t + b t ≤ M)
    (w : List Bool) (P : Finset ι) (hp : P.Nonempty)
    (ha : (P.filter fun x => z < a x).card ≤ w.count true)
    (hb : (P.filter fun x => M-z < b x).card ≤ w.count false) :
    value a b (true :: w) P - value a b (false :: w) P ≤ M := by
  rw [value, value, dif_pos hp, dif_pos hp]
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup' hp (fun x => a x + value a b w (P.erase x))
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_inf' hp (fun x => -b x + value a b w (P.erase x))
  rw [ei,ej]
  linarith [compare_openings a b M z hc w P i j hi hj (fun _ => ha) (fun _ => hb)]

/-- Every maximum-total item meeting the count threshold is optimal
for the first move of either player. The future word can be arbitrary. -/
theorem take_max_total (M z : ℚ) (hc : ∀ t, a t + b t ≤ M)
    (w : List Bool) (P : Finset ι) (t : ι) (ht : t ∈ P) (hM : a t + b t = M)
    (ha : (P.filter fun x => z < a x).card ≤ w.count true)
    (hb : (P.filter fun x => M-z < b x).card ≤ w.count false) :
    value a b (true :: w) P = a t + value a b w (P.erase t) ∧
    value a b (false :: w) P = -b t + value a b w (P.erase t) := by
  have hp : P.Nonempty := ⟨t,ht⟩
  have h := gap_upper a b M z hc w P hp ha hb
  rw [value, value, dif_pos hp, dif_pos hp] at h ⊢
  have A := le_sup' (fun x => a x + value a b w (P.erase x)) ht
  have B := inf'_le (fun x => -b x + value a b w (P.erase x)) ht
  constructor <;> linarith

/-- Only Alice's personal rank is needed to certify an Alice opening. -/
theorem take_own_rank (M : ℚ) (hc : ∀ t, a t + b t ≤ M)
    (w : List Bool) (P : Finset ι) (t : ι) (ht : t ∈ P) (hM : a t + b t = M)
    (ha : (P.filter fun x => a t < a x).card ≤ w.count true) :
    value a b (true :: w) P = a t + value a b w (P.erase t) := by
  have hp : P.Nonempty := ⟨t,ht⟩
  rw [value, dif_pos hp]
  refine le_antisymm ?_ (le_sup' (fun x => a x + value a b w (P.erase x)) ht)
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup' hp (fun x => a x + value a b w (P.erase x))
  rw [ei]
  have H := compare_openings a b M (a t) hc w P i t hi ht
    (fun _ => ha) (fun e => by exfalso; linarith)
  linarith

end
end Draft423115
#print axioms Draft423115.exchange
#print axioms Draft423115.gap_upper
#print axioms Draft423115.take_max_total
#print axioms Draft423115.take_own_rank
