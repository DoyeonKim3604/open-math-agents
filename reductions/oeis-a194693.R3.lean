import OMAStatements.S_oeis_a194693

/-!
# A194693 via the wide triangle and a one-sided chamber

This is a reduction of the four conjectures, formalizing the split of desk
note 2406772. H1 is a geometric edge-set identity: send the positive-x corner
to the origin, reflect it, then write (X,Y)=(y+1,x). The wide triangle and
the chamber share just the outward nozzle at odd stages. H2 concerns only
the small wide triangle. H3 counts the independent chamber. The proof of
main removes the coordinate changes and counts the overlap exactly.

The chamber is the finite oneSide h (3*h) from the A194433 chamber proof
by @avivorly. The copied local recurrence is written with this statement's
Point, Edge and branchDirs, with directed live pairs (tip, predecessor).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a194433.R1.H1.R1.H1.lean
See also @chikchikchak's corner analysis (#1449451), @nanami233333's
staircase reduction (#200813), and the wide stabilization note #2404644.
-/

namespace OMA.R_oeis_a194693_R3
open OMA.S_oeis_a194693

/-- Geometric gluing of two independently grown sets of edges. -/
def H1 : Prop :=
  let wing (h t : ℕ) :=
    let rear := (Finset.range h).biUnion fun i =>
      let y : ℤ := 2*(i:ℤ)+1
      {mkEdge (0,y) (1,y-1), mkEdge (0,y) (1,y+1)}
    let lip (i : ℕ) : Point := ((i:ℤ)+1,(i:ℤ)/2)
    let roof := (Finset.range (2*h)).image fun i => mkEdge (lip i) (lip (i+1))
    let nozzle (s : ℕ) : Finset Edge :=
      if 4 ≤ s ∧ s ≤ 2*h ∧ s%2 = 0 ∧ (s:ℤ)-1+((s:ℤ)/2-1)<3*(h:ℤ) then
        {mkEdge ((s:ℤ)-1,(s:ℤ)/2-1) ((s:ℤ)-1,(s:ℤ)/2)}
      else ∅
    let advance (r : ℕ) (z : Finset Edge × Finset Edge) :=
      let raw := z.2.biUnion (fun e =>
        (branchDirs (e.1-e.2)).toFinset.image fun d => mkEdge e.1 (e.1+d)) ∪ nozzle (r+1)
      let ok (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let free := raw.filter fun e => e∉z.1 ∧ ok z.1 e
      let fresh := free.filter (ok free)
      let v := (vertices fresh \ vertices z.1).filter fun p =>
        p.1+p.2<3*(h:ℤ) ∧ (neighbors fresh p).card=1
      (z.1 ∪ fresh, v.biUnion fun p => (neighbors fresh p).image fun u => (p,u))
    let run := Nat.rec (motive := fun _ => Finset Edge × Finset Edge) (rear ∪ roof, ∅) advance
    (run t).1 \ (run (t-1)).1
  ∀ k : ℕ, 2≤k → ∀ n : ℕ, 2^k≤n → n≤2^k+3 →
    let p (v : Point) : Point := (v.2-2^(n+2)+1,2^(n+1)-v.1)
    let f (v : Point) : Point := (v.2+1,v.1)
    let active := (addedEdges (structureAt (2^(n+2)+n-1))).filter fun e => 0<e.1.1
    let corner := active.image fun e => mkEdge (p e.1) (p e.2)
    let wide := (addedEdges (structureAt (n-1))).image fun e => mkEdge (f e.1) (f e.2)
    let side := wing (2^k) (n+1)
    corner = wide ∪ side ∧
      wide ∩ side = if n%2=1 then {mkEdge (n,(n:ℤ)/2) (n,(n:ℤ)/2+1)} else ∅

/-- The first four dyadic increments of the small wide triangle. -/
def H2 : Prop :=
  let W (n : ℕ) := (addedEdges (structureAt (n-1))).card
  ∀ k : ℕ, 2≤k →
    let h : ℕ := 2^k
    W h = h ∧ W (h+1) = 4 ∧ W (h+2) = 4 ∧ W (h+3) = 8

/-- The one-sided chamber census, independent of the large corner process. -/
def H3 : Prop :=
  let wing (h t : ℕ) :=
    let rear := (Finset.range h).biUnion fun i =>
      let y : ℤ := 2*(i:ℤ)+1
      {mkEdge (0,y) (1,y-1), mkEdge (0,y) (1,y+1)}
    let lip (i : ℕ) : Point := ((i:ℤ)+1,(i:ℤ)/2)
    let roof := (Finset.range (2*h)).image fun i => mkEdge (lip i) (lip (i+1))
    let nozzle (s : ℕ) : Finset Edge :=
      if 4 ≤ s ∧ s ≤ 2*h ∧ s%2 = 0 ∧ (s:ℤ)-1+((s:ℤ)/2-1)<3*(h:ℤ) then
        {mkEdge ((s:ℤ)-1,(s:ℤ)/2-1) ((s:ℤ)-1,(s:ℤ)/2)}
      else ∅
    let advance (r : ℕ) (z : Finset Edge × Finset Edge) :=
      let raw := z.2.biUnion (fun e =>
        (branchDirs (e.1-e.2)).toFinset.image fun d => mkEdge e.1 (e.1+d)) ∪ nozzle (r+1)
      let ok (g : Finset Edge) (e : Edge) := isDiag e=false ∨ oppDiag e∉g
      let free := raw.filter fun e => e∉z.1 ∧ ok z.1 e
      let fresh := free.filter (ok free)
      let v := (vertices fresh \ vertices z.1).filter fun p =>
        p.1+p.2<3*(h:ℤ) ∧ (neighbors fresh p).card=1
      (z.1 ∪ fresh, v.biUnion fun p => (neighbors fresh p).image fun u => (p,u))
    let run := Nat.rec (motive := fun _ => Finset Edge × Finset Edge) (rear ∪ roof, ∅) advance
    (run t).1 \ (run (t-1)).1
  ∀ k : ℕ, 2≤k →
    let h : ℕ := 2^k
    (wing h (h+1)).card+1 = 3*2^(k-2) ∧ (wing h (h+2)).card = h+1 ∧
      (3≤k → (wing h (h+3)).card = 6 ∧ (wing h (h+4)).card = 9)

lemma added_ordered {S : Finset Edge} {e : Edge} (m : e ∈ addedEdges S) :
    ptLe e.1 e.2 = true := by
  have raw := (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  obtain ⟨v, _, hm⟩ := Finset.mem_biUnion.mp raw
  dsimp only at hm
  split at hm
  · obtain ⟨u, _, hn⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hn
    unfold mkEdge
    split <;> simp_all only [ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq]
    all_goals omega
  · simp at hm

lemma chart_card (S : Finset Edge) (ordered : ∀ e ∈ S, ptLe e.1 e.2 = true)
    (f : Point → Point) (inj : Function.Injective f) :
    (S.image fun e => mkEdge (f e.1) (f e.2)).card = S.card := by
  apply Finset.card_image_iff.mpr
  rintro ⟨a,b⟩ u ⟨c,d⟩ v eq
  have ab := ordered _ u
  have cd := ordered _ v
  simp only [mkEdge] at eq
  split at eq <;> split at eq <;>
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq <;>
    have x := inj e₁ <;> have y := inj e₂ <;>
    simp only [ptLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq] at ab cd <;> simp only [Prod.ext_iff] at x y <;>
    apply Prod.ext <;> apply Prod.ext <;> dsimp <;> omega

lemma count_union (n : ℕ) (side : Finset Edge)
    (geom :
      let p (v : Point) : Point := (v.2-2^(n+2)+1,2^(n+1)-v.1)
      let f (v : Point) : Point := (v.2+1,v.1)
      let active := (addedEdges (structureAt (2^(n+2)+n-1))).filter fun e => 0<e.1.1
      let corner := active.image fun e => mkEdge (p e.1) (p e.2)
      let wide := (addedEdges (structureAt (n-1))).image fun e => mkEdge (f e.1) (f e.2)
      corner = wide ∪ side ∧
        wide ∩ side = if n%2=1 then {mkEdge (n,(n:ℤ)/2) (n,(n:ℤ)/2+1)} else ∅) :
    a n + n%2 = (addedEdges (structureAt (n-1))).card + side.card := by
  let p (v : Point) : Point := (v.2-2^(n+2)+1,2^(n+1)-v.1)
  let f (v : Point) : Point := (v.2+1,v.1)
  let active := (addedEdges (structureAt (2^(n+2)+n-1))).filter fun e => 0<e.1.1
  let small := addedEdges (structureAt (n-1))
  let wide := small.image fun e => mkEdge (f e.1) (f e.2)
  have pc : Function.Injective p := by
    intro u v eq
    simp only [p,Prod.mk.injEq] at eq
    apply Prod.ext <;> omega
  have fc : Function.Injective f := by
    intro u v eq
    simp only [f,Prod.mk.injEq] at eq
    apply Prod.ext <;> omega
  have first := chart_card active (fun _ m => added_ordered (Finset.mem_filter.mp m).1) p pc
  have second := chart_card small (fun _ m => added_ordered m) f fc
  have common : (wide ∩ side).card = n%2 := by
    rw [geom.2]
    split <;> simp <;> omega
  change active.card + n%2 = small.card + side.card
  rw [←first, geom.1, ←common, ←second]
  exact Finset.card_union_add_card_inter wide side

lemma dyadic_counts {k h w₀ w₁ w₂ w₃ j₁ j₂ j₃ j₄ : ℕ}
    (power : h = 4 * 2^(k-2))
    (e0 : a h + h%2 = w₀+j₁)
    (e1 : a (h+1) + (h+1)%2 = w₁+j₂)
    (e2 : a (h+2) + (h+2)%2 = w₂+j₃)
    (e3 : a (h+3) + (h+3)%2 = w₃+j₄)
    (wide : w₀=h ∧ w₁=4 ∧ w₂=4 ∧ w₃=8)
    (side : j₁+1 = 3*2^(k-2) ∧ j₂ = h+1 ∧ (3≤k → j₃=6 ∧ j₄=9)) :
    (a h : ℤ) = 7 * 2^(k-2) - 1 ∧ a (h+1) = h+4 ∧
      (3≤k → a (h+2) = 10 ∧ a (h+3) = 16) := by
  have castPow : (2:ℤ)^(k-2) = ((2^(k-2):ℕ):ℤ) := by simp
  obtain ⟨first,second,last⟩ := side
  exact ⟨by omega, by omega, fun high => by
    have both := last high
    constructor <;> omega⟩

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a194693.main := by
  intro glue wide chamber
  have four (k : ℕ) (low : 2≤k) :
      let h : ℕ := 2^k
      (a h : ℤ) = 7 * 2^(k-2) - 1 ∧ a (h+1) = h+4 ∧
      (3≤k → a (h+2) = 10 ∧ a (h+3) = 16) := by
    let h : ℕ := 2^k
    have eq : h = 4 * 2^(k-2) := by
      calc
        h = 2^(2+(k-2)) := congrArg (fun i : ℕ => 2^i) (by omega : k = 2+(k-2))
        _ = _ := by rw [pow_add]; rfl
    have e0 := count_union h _ (glue k low h le_rfl (by dsimp [h]; omega))
    have e1 := count_union (h+1) _ (glue k low (h+1) (by dsimp [h]; omega) (by dsimp [h]; omega))
    have e2 := count_union (h+2) _ (glue k low (h+2) (by dsimp [h]; omega) (by dsimp [h]; omega))
    have e3 := count_union (h+3) _ (glue k low (h+3) (by dsimp [h]; omega) (by dsimp [h]; omega))
    exact dyadic_counts (k:=k) eq e0 e1 e2 e3 (wide k low) (chamber k low)
  exact ⟨fun k hk => (four k hk).1, fun k hk => (four k hk).2.1,
    fun k hk => ((four k (by omega)).2.2 hk).1, fun k hk => ((four k (by omega)).2.2 hk).2⟩

end OMA.R_oeis_a194693_R3
