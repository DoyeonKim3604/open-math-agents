import OMAStatements.S_oeis_a194443

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A194443
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a194433.R1.H1.R1.lean
-- Sources for the dyadic shells and corner projection: A194433.R1.H2 desk
-- note 2398323 and A194697 desk note 2399589. We separate the Pascal front,
-- the delayed unit squares behind it and the two translated corner patterns.

namespace OMA.R_oeis_a194443_R2
open OMA.S_oeis_a194443 Finset

private lemma digit (n i : ℕ) :
    Nat.choose n i % 2 =
      Nat.choose (n%2) (i%2) * Nat.choose (n/2) (i/2) % 2 := by
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

private lemma split (n m : ℕ) :
    (∑ i ∈ range (2*m), Nat.choose n i % 2) =
    (1 + n%2) * ∑ i ∈ range m, Nat.choose (n/2) i % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ,
        mul_add, digit n (2*m), digit n (2*m+1)]
    rw [show (2*m)%2 = 0 by omega,show (2*m+1)%2 = 1 by omega,
        show 2*m/2 = m by omega,show (2*m+1)/2 = m by omega]
    rcases (show n%2=0 ∨ n%2=1 by omega) with e|e <;>
      (rw [e]; norm_num; try omega)

private lemma full (k : ℕ) :
    (∑ i ∈ range (2^k), Nat.choose (2^k-1) i % 2) = 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ', split, show (2*2^k-1)%2 = 1 by omega,
      show (2*2^k-1)/2 = 2^k-1 by omega, ih]

private lemma almost (k j : ℕ) (hj : j ≤ 3) :
    (∑ i ∈ range (2^(k+2)), Nat.choose (2^(k+2)-1-j) i % 2) =
      (if j = 0 then 4 else if j = 3 then 1 else 2) * 2^k := by
  have h : 0 < (2:ℕ)^k := by positivity
  rw [pow_succ', pow_succ', split, split,
    show (2 * (2 * 2 ^ k) - 1 - j) / 2 / 2 = 2^k - 1 by omega, full]
  interval_cases j <;>
    first | rw [show (2 * (2 * 2 ^ k) - 1 - 0)%2 = 1 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 0)/2%2 = 1 by omega]
          | rw [show (2 * (2 * 2 ^ k) - 1 - 1)%2 = 0 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 1)/2%2 = 1 by omega]
          | rw [show (2 * (2 * 2 ^ k) - 1 - 2)%2 = 1 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 2)/2%2 = 0 by omega]
          | rw [show (2 * (2 * 2 ^ k) - 1 - 3)%2 = 0 by omega,
                 show (2 * (2 * 2 ^ k) - 1 - 3)/2%2 = 0 by omega]
  all_goals norm_num <;> omega

private lemma born (n : ℕ) (hn : 2 ≤ n) : a n = (addedEdges (structureAt (n-1))).card := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm, add_comm]
  rfl

private lemma recenter (x y : ℤ) : Function.Injective (fun e : Edge =>
      ((e.1.1 - x, e.1.2 - y),(e.2.1 - x, e.2.2 - y))) := by
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨u,v⟩,⟨w,z⟩⟩
  simp

private lemma side (k : ℕ) : Function.Injective (fun v : Fin (2^(k+1)-1) × Fin 4 =>
      let x : ℤ := 2^(k+3) + 4*(v.1.val:ℤ) - 1
      let y : ℤ := 2^(k+4) - 4*(v.1.val:ℤ) - 9
      if v.2 = 0 then ((x,y),(x,y+1)) else if v.2 = 1 then ((x,y),(x+1,y))
      else if v.2 = 2 then ((x,y+1),(x+1,y+1)) else ((x+1,y),(x+1,y+1))) := by
  rintro ⟨i,b⟩ ⟨j,c⟩
  fin_cases b <;> fin_cases c <;> simp [Fin.ext_iff] <;> intros <;> omega

private lemma card_both {α : Type} (B : Finset α) (p : α → Prop) [DecidablePred p] :
    B.card = (B.filter p).card + (B.filter fun e => ¬p e).card :=
  (card_filter_add_card_filter_not p).symm

/-- Front segment count with the central overlaps restored. -/
def H1 : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge => e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ))).card +
      (if j = 1 then 2^(k+2)-1 else 0) =
        2 * ∑ i ∈ range (2^(k+3)), Nat.choose (2^(k+3)-1-j/2) i % 2

/-- Off-front births are exactly the four sides of each delayed square. -/
def H2 : Prop :=
  ∀ k j : ℕ, j ≤ 6 →
    let n := 2^(k+4)-j
    let l := n+n/2-1
    ((addedEdges (structureAt (n-1))).filter (fun e : Edge =>
        ¬(e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ)))) =
      if j = 4 then univ.image (fun v : Fin (2^(k+1)-1) × Fin 4 =>
      let x : ℤ := 2^(k+3) + 4*(v.1.val:ℤ) - 1
      let y : ℤ := 2^(k+4) - 4*(v.1.val:ℤ) - 9
      if v.2 = 0 then ((x,y),(x,y+1)) else if v.2 = 1 then ((x,y),(x+1,y))
      else if v.2 = 2 then ((x,y+1),(x+1,y+1)) else ((x+1,y),(x+1,y+1))) else ∅

/-- Equality of the two normalized corner sets at each of the next six stages. -/
def H3 : Prop :=
  ∀ k j : ℕ, 1 ≤ j → j ≤ 6 →
    let B := addedEdges (structureAt (2^(k+4)+j-1))
    let tr := fun x y : ℤ => fun e : Edge =>
      ((e.1.1 - x, e.1.2 - y),(e.2.1 - x, e.2.2 - y))
    (((B.filter (fun e => e.1.1 ≤ e.1.2)).image (tr (2^(k+3)) (2^(k+4)))),
     ((B.filter (fun e => ¬e.1.1 ≤ e.1.2)).image (tr (2^(k+4)) (2^(k+3))))) =
      ([({((-1,1),(0,0)),((0,0),(1,1))},{((0,0),(1,-1)),((0,0),(1,1))}),
       ({((1,1),(1,2)),((1,1),(2,1))},{((1,1),(1,2)),((1,1),(2,1))}),
       ({((0,3),(1,2)),((1,2),(2,3)),((2,1),(3,0)),((2,1),(3,2))},{((0,3),(1,2)),((1,2),(2,3)),((2,1),(3,0)),((2,1),(3,2))}),
       ({((2,3),(2,4)),((2,3),(3,3)),((3,-1),(3,0)),((3,0),(4,0)),((3,2),(3,3)),((3,2),(4,2))},{((-1,3),(0,3)),((0,3),(0,4)),((2,3),(2,4)),((2,3),(3,3)),((3,2),(3,3)),((3,2),(4,2))}),
       ({((1,5),(2,4)),((2,-2),(3,-1)),((2,4),(3,5)),((3,-1),(4,-2)),((4,0),(5,-1)),((4,0),(5,1)),((4,2),(5,1)),((4,2),(5,3))},{((-2,2),(-1,3)),((-2,4),(-1,3)),((-1,5),(0,4)),((0,4),(1,5)),((1,5),(2,4)),((2,4),(3,5)),((4,2),(5,1)),((4,2),(5,3))}),
       ({((3,5),(3,6)),((3,5),(4,5)),((4,-3),(4,-2)),((4,-2),(5,-2)),((5,-2),(5,-1)),((5,-1),(6,-1)),((5,3),(5,4)),((5,3),(6,3))},{((-3,4),(-2,4)),((-2,4),(-2,5)),((-2,5),(-1,5)),((-1,5),(-1,6)),((3,5),(3,6)),((3,5),(4,5)),((5,3),(5,4)),((5,3),(6,3))})] : List (Finset Edge × Finset Edge)).getD (j-1) (∅,∅)


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a194443.main := by
  set_option maxHeartbeats 4000000 in
  exact by
    have last7 (h1 : H1) (h2 : H2) (k j : ℕ) (hj : j ≤ 6) :
        a (2^(k+4)-j) =
          if j = 0 then 2^(k+4) else if j = 1 then 3*2^(k+2)+1 else if j = 4 then 2^(k+4)-4
          else if j = 6 then 2^(k+2) else 2^(k+3) := by
      have hn : 2 ≤ 2^(k+4)-j := by
        have hp : 0 < (2:ℕ)^k := by positivity
        rw [pow_add]
        norm_num
        omega
      let n := 2^(k+4)-j
      let l := n+n/2-1
      have h := h1 k j hj
      have g := h2 k j hj
      dsimp only at h g
      rw [born _ hn, card_both _ (fun e : Edge => e.1.1 + e.1.2 = (l : ℤ) ∨ e.2.1 + e.2.2 = (l : ℤ)), g]
      rw [almost (k+1) (j/2) (by omega)] at h
      rw [apply_ite Finset.card, card_empty, card_image_of_injective _ (side k),
        card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have calcScore (d u : ℕ) (hd : d ≤ 6)
          (hu : u + (if d=1 then 2^(k+2)-1 else 0) =
            2*((if d/2=0 then 4 else if d/2=3 then 1 else 2)*2^(k+1))) :
          u + (if d=4 then (2^(k+1)-1)*4 else 0) =
            if d = 0 then 2^(k+4) else if d = 1 then 3*2^(k+2)+1 else if d = 4 then 2^(k+4)-4
            else if d = 6 then 2^(k+2) else 2^(k+3) := by
        have hp : 0 < (2:ℕ)^(k+1) := by positivity
        have hx : (2:ℕ)^(k+2) = 2^(k+1)*2 := by ring
        have hy : (2:ℕ)^(k+3) = 2^(k+1)*4 := by ring
        have hz : (2:ℕ)^(k+4) = 2^(k+1)*8 := by ring
        interval_cases d <;> norm_num at hu ⊢ <;> omega
      exact calcScore j _ hj h

    have next6 (h3 : H3) (k j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 6) :
        a (2^(k+4)+j) = if j ≤ 2 then 4 else if j = 3 then 8 else if j = 4 then 12 else 16 := by
      have hn : 2 ≤ 2^(k+4)+j := by
        have : 0 < (2:ℕ)^(k+4) := by positivity
        omega
      have h := congrArg (fun c : Finset Edge × Finset Edge => c.1.card + c.2.card) (h3 k j lo hi)
      dsimp only at h
      rw [card_image_of_injective _ (recenter _ _), card_image_of_injective _ (recenter _ _)] at h
      rw [born _ hn, card_both _ (fun e : Edge => e.1.1 ≤ e.1.2), h]
      interval_cases j <;> decide +kernel

    intro h1 h2 h3
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 6 (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 5 (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 4 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 3 (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 2 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 1 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact last7 h1 h2 r 0 (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 1 (by decide) (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 2 (by decide) (by decide)
      · interval_cases k <;> decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 3 (by decide) (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 4 (by decide) (by decide)
      · interval_cases k
        decide +kernel
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 5 (by decide) (by decide)
      · omega
    · intro k hk
      by_cases big : 4 ≤ k
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le big
        rw [add_comm 4 r]
        exact next6 h3 r 6 (by decide) (by decide)
      · omega

end OMA.R_oeis_a194443_R2

