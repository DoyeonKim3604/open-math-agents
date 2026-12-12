import Mathlib

/-!
A long injective path for the square-discriminant permutation problem.
Original question: https://mathoverflow.net/questions/514678
Source of the six-term progression: https://lefttosolve.com/api/desk/board?problem=mo-514678&since=1462275 (note 1462276).
Source of the ten-term progression: https://lefttosolve.com/api/desk/board?problem=mo-514678&since=2401997 (notes 2401998 and 2402000).
The high block starts at slot 1 of old row j+3, ending at slot 0 of old row j+4.
The two new entries -2,-3 connect the low part directly to this high block.
This frees the zero slot for a second copy of the high block, reflected and negated.
-/

namespace SquarePacking514678

def D (x y z : ℤ) : ℤ := y^2 - 4*x*z

private def row (j i : ℤ) : ℤ :=
  if i = 0 then 2-3*j else if i = 1 then -6*j else if i = 2 then -3*j-2
  else if i = 3 then 3*j-2 else if i = 4 then 6*j else 3*j+2

private def core (i : ℤ) := row (i/6+1) (i%6)
private def low (i : ℤ) := if i = 0 then -3 else if i = 1 then -2 else core (i+1)

private theorem core_valid (i : ℤ) :
    IsSquare (D (core i) (core (i+1)) (core (i+2))) := by
  unfold core
  rw [show (i+1)/6 = i/6 + (i%6+1)/6 by omega, show (i+2)/6 = i/6 + (i%6+2)/6 by omega,
      show (i+1)%6 = (i%6+1)%6 by omega, show (i+2)%6 = (i%6+2)%6 by omega]
  have h₁ : 0 ≤ i%6 := by omega
  have h₂ : i%6 < 6 := by omega
  generalize i%6 = r at *
  interval_cases r <;> norm_num [row, D]
  · exact ⟨4, by ring⟩
  · exact ⟨9*(i/6+1)-2, by ring⟩
  · exact ⟨9*(i/6+1)+2, by ring⟩
  · exact ⟨4, by ring⟩
  · exact ⟨9*(i/6+1)+2, by ring⟩
  · exact ⟨9*(i/6+1)+7, by ring⟩

private theorem low_valid (i : ℤ) (hi : 0 ≤ i) :
    IsSquare (D (low i) (low (i+1)) (low (i+2))) := by
  by_cases h : i ≤ 1
  · interval_cases i
    · exact ⟨4, by norm_num [low, core, row, D]⟩
    · exact ⟨7, by norm_num [low, core, row, D]⟩
  · have l : ∀ j > (1 : ℤ), low j = core (j+1) := by
      intro j hj
      simp [low, show j ≠ 0 by omega, show j ≠ 1 by omega]
    rw [l i (by omega), l (i+1) (by omega), l (i+2) (by omega),
      show i+2+1 = i+1+2 by omega]
    exact core_valid (i+1)

private theorem core_bounds {m i : ℤ} (h : 0 ≤ i) (hi : i < 6*m) :
    |core i| ≤ 6*m ∧ core i ≠ 0 ∧ core i ≠ -2 ∧ core i ≠ -3 ∧
    (|core i| ≤ 3*m+2 ∨ |core i| % 6 = 0) := by
  unfold core
  have hk : 1 ≤ i/6+1 ∧ i/6+1 ≤ m := by omega
  have hr : 0 ≤ i%6 ∧ i%6 < 6 := by omega
  obtain ⟨h₁,h₂⟩ := hr
  generalize i%6 = r at *
  interval_cases r <;> norm_num [row] <;> rw [abs_eq_max_neg] <;> omega

private theorem low_bounds {m i : ℤ} (hm : 0 < m) (h : 0 ≤ i) (hi : i < 6*m-1) :
    |low i| ≤ 6*m ∧ low i ≠ 0 ∧ (|low i| ≤ 3*m+2 ∨ |low i| % 6 = 0) := by
  have ⟨a,b,_,_,c⟩ := core_bounds (m:=m) (i:=i+1) (by omega) (by omega)
  unfold low
  split_ifs
  · norm_num; omega
  · norm_num; omega
  · exact ⟨a,b,c⟩

set_option maxHeartbeats 2000000 in
private theorem row_inj (j k r s : ℤ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hr : 0 ≤ r) (hr' : r < 6) (hs : 0 ≤ s) (hs' : s < 6)
    (he : row j r = row k s) : j=k ∧ r=s := by
  interval_cases r <;> interval_cases s <;> norm_num [row] at he ⊢ <;> omega

private theorem low_inj {m i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hi' : i < 6*m-1) (hj' : j < 6*m-1) (h : low i = low j) : i=j := by
  have ⟨_,_,a,b,_⟩ := core_bounds (m:=m) (i:=i+1) (by omega) (by omega)
  have ⟨_,_,c,d,_⟩ := core_bounds (m:=m) (i:=j+1) (by omega) (by omega)
  unfold low at h
  split_ifs at h <;> try omega
  have he := row_inj ((i+1)/6+1) ((j+1)/6+1) ((i+1)%6) ((j+1)%6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
  omega

private def band (j i : ℤ) : ℤ :=
  if i = 0 then 108*j+146 else if i = 1 then 144*j+200 else if i = 2 then 144*j+184
  else if i = 3 then 108*j+142 else if i = 4 then 162*j+201 else if i = 5 then 108*j+166
  else if i = 6 then 144*j+136 else if i = 7 then 144*j+392 else if i = 8 then 108*j+230
  else 162*j+393

private def mag (J i : ℤ) := band (J + i/10) (i%10)
private def high (J i : ℤ) := if i%4 < 2 then mag J i else -mag J i

set_option maxHeartbeats 2500000 in
private theorem band_inj (j k r s : ℤ)
    (hr : 0 ≤ r) (hr' : r < 10) (hs : 0 ≤ s) (hs' : s < 10)
    (he : band j r = band k s) : j=k ∧ r=s := by
  interval_cases r <;> interval_cases s <;> norm_num [band] at he ⊢ <;> omega

private theorem mag_range {J i : ℤ} (h : 7 ≤ J) (hi : 0 ≤ i) (hi' : i < 10*(J/3)) :
    108*J+140 < mag J i ∧ mag J i ≤ 216*J+276 ∧ mag J i % 6 ≠ 0 := by
  unfold mag
  have h₁ : 0 ≤ i%10 := by omega
  have h₂ : i%10 < 10 := by omega
  generalize i%10 = r at *
  interval_cases r <;> norm_num [band] <;> omega

private theorem mag_inj {J i j : ℤ} (h : mag J i = mag J j) : i=j := by
  have he := band_inj (J+i/10) (J+j/10) (i%10) (j%10)
    (by omega) (by omega) (by omega) (by omega) h
  omega

set_option maxHeartbeats 1000000 in
private theorem high_valid (J i : ℤ) :
    IsSquare (D (high J i) (high J (i+1)) (high J (i+2))) := by
  have eq : D (high J i) (high J (i+1)) (high J (i+2)) =
      (mag J (i+1))^2 + 4*mag J i*mag J (i+2) := by
    unfold D high
    split_ifs <;> first | omega | ring
  rw [eq]
  unfold mag
  rw [show (i+1)/10 = i/10 + (i%10+1)/10 by omega,
      show (i+2)/10 = i/10 + (i%10+2)/10 by omega,
      show (i+1)%10 = (i%10+1)%10 by omega, show (i+2)%10 = (i%10+2)%10 by omega]
  have h₁ : 0 ≤ i%10 := by omega
  have h₂ : i%10 < 10 := by omega
  generalize i%10 = r at *
  interval_cases r <;> norm_num [band]
  · exact ⟨288*(J+i/10)+384, by ring⟩
  · exact ⟨288*(J+i/10)+384, by ring⟩
  · exact ⟨324*(J+i/10)+410, by ring⟩
  · exact ⟨270*(J+i/10)+367, by ring⟩
  · exact ⟨324*(J+i/10)+370, by ring⟩
  · exact ⟨288*(J+i/10)+528, by ring⟩
  · exact ⟨288*(J+i/10)+528, by ring⟩
  · exact ⟨324*(J+i/10)+818, by ring⟩
  · exact ⟨270*(J+i/10)+623, by ring⟩
  · exact ⟨324*(J+i/10)+778, by ring⟩


private def span (J : ℤ) := 10*(J/3)
private def mirror (J i : ℤ) :=
  if i < span J then high J i else if i = span J then 0 else -high J (2*span J-i)

def path (J i : ℤ) : ℤ :=
  if i < 0 then low (-1-i) else mirror J i

private theorem mag_pos {J i : ℤ} (h : 7 ≤ J) (hi : 0 ≤ i) (hi' : i < span J) :
    0 < mag J i ∧ |high J i| = mag J i := by
  have r := mag_range h hi hi'
  have p : 0 < mag J i := by omega
  exact ⟨p, by unfold high; split <;> simp [abs_of_pos p]⟩

private theorem mirror_inj {J i j : ℤ} (h : 7 ≤ J)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hi' : i ≤ 2*span J) (hj' : j ≤ 2*span J)
    (he : mirror J i = mirror J j) : i=j := by
  have unique : ∀ u v, 0 ≤ u → u < span J → 0 ≤ v → v < span J →
      |high J u| = |high J v| → u = v := by
    intro u v hu hu' hv hv' hh
    rw [(mag_pos h hu hu').2, (mag_pos h hv hv').2] at hh
    exact mag_inj hh
  have nz : ∀ u, 0 ≤ u → u < span J → high J u ≠ 0 := by
    intro u hu hu' hu0
    have ⟨p,k⟩ := mag_pos h hu hu'
    rw [hu0,abs_zero] at k
    omega
  have opp : ∀ u v, 0 ≤ u → u < span J → 0 ≤ v → v < span J →
      high J u ≠ -high J v := by
    intro u v hu hu' hv hv' h'
    have uv := unique u v hu hu' hv hv' (by rw [h',abs_neg])
    subst v
    exact nz u hu hu' (by omega)
  unfold mirror at he
  split_ifs at he
  · exact unique i j hi (by omega) hj (by omega) (congrArg abs he)
  · exact (nz i hi (by omega) he).elim
  · exact (opp _ _ hi (by omega) (by omega) (by omega) he).elim
  · exact (nz j hj (by omega) he.symm).elim
  · omega
  · exact (nz (2*span J-j) (by omega) (by omega) (by omega)).elim
  · exact (opp _ _ hj (by omega) (by omega) (by omega) he.symm).elim
  · exact (nz (2*span J-i) (by omega) (by omega) (by omega)).elim
  · have h' := unique (2*span J-i) (2*span J-j) (by omega) (by omega) (by omega)
      (by omega) (congrArg abs (neg_inj.mp he))
    omega

private theorem mirror_bounds {J i : ℤ} (h : 7 ≤ J)
    (hi : 0 ≤ i) (hi' : i ≤ 2*span J) :
    |mirror J i| ≤ 216*J+276 ∧
    (mirror J i = 0 ∨ 108*J+140 < |mirror J i| ∧ |mirror J i| % 6 ≠ 0) := by
  unfold mirror
  split_ifs
  · have g := mag_range h hi (show i < span J by omega)
    rw [(mag_pos h hi (by omega)).2]
    exact ⟨g.2.1, Or.inr ⟨g.1,g.2.2⟩⟩
  · simp; omega
  · have g := mag_range h (i:=2*span J-i) (by omega) (show 2*span J-i < span J by omega)
    rw [abs_neg,(mag_pos h (by omega) (by omega)).2]
    exact ⟨g.2.1, Or.inr ⟨g.1,g.2.2⟩⟩

private theorem mirrored_valid {J i : ℤ} :
    IsSquare (D (mirror J i) (mirror J (i+1)) (mirror J (i+2))) := by
  by_cases il : i+2 < span J
  · simpa [mirror, il, show i < span J by omega, show i+1 < span J by omega]
      using high_valid J i
  by_cases ir : span J < i
  · have g : D (mirror J i) (mirror J (i+1)) (mirror J (i+2)) =
        D (high J (2*span J-(i+2))) (high J (2*span J-(i+2)+1))
          (high J (2*span J-(i+2)+2)) := by
      unfold mirror
      split_ifs <;> try omega
      rw [show 2*span J-(i+2)+1 = 2*span J-(i+1) by omega,
        show 2*span J-(i+2)+2 = 2*span J-i by omega]
      unfold D
      ring
    exact g.symm ▸ high_valid J (2*span J-(i+2))
  rcases (show i = span J ∨ i+1 = span J ∨ i+2 = span J by omega) with e|e|e
  · exact ⟨mirror J (i+1), by simp only [D, show mirror J i = 0 by simp [mirror,e]]; ring⟩
  · have r : mirror J (i+2) = -mirror J i := by
      unfold mirror
      split_ifs <;> try omega
      rw [show 2*span J-(i+2)=i by omega]
    exact ⟨2*mirror J i, by rw [D,r,show mirror J (i+1) = 0 by simp [mirror,e]]; ring⟩
  · exact ⟨mirror J (i+1), by simp only [D, show mirror J (i+2) = 0 by simp [mirror,e]]; ring⟩

def firstRow (r : ℤ) : ℤ := 216*r^2 + 85*r + 7

theorem bridge₁ (r : ℤ) :
    D (-2) (-3) (108 * firstRow r + 146) = (432*r+85)^2 := by
  unfold D firstRow
  ring

theorem bridge₂ (J : ℤ) :
    D (-3) (108*J+146) (144*J+200) = (108*J+154)^2 := by
  unfold D
  ring

theorem path_valid {r : ℤ} (hr : 0 ≤ r) (i : ℤ) :
    IsSquare (D (path (firstRow r) i) (path (firstRow r) (i+1))
      (path (firstRow r) (i+2))) := by
  have hj : 7 ≤ firstRow r := by unfold firstRow; nlinarith [sq_nonneg r]
  have hl : 2 ≤ span (firstRow r) := by unfold span; omega
  by_cases e : 0 ≤ i
  · simpa [path, not_lt.mpr e, show ¬i+1 < 0 by omega, show ¬i+2 < 0 by omega]
      using mirrored_valid (J:=firstRow r) (i:=i)
  by_cases g : i+2 < 0
  · have v := low_valid (-1-(i+2)) (by omega)
    rw [show -1-(i+2)+1 = -1-(i+1) by omega, show -1-(i+2)+2 = -1-i by omega] at v
    unfold path
    split_ifs <;> try omega
    rw [show D (low (-1-i)) (low (-1-(i+1))) (low (-1-(i+2))) =
        D (low (-1-(i+2))) (low (-1-(i+1))) (low (-1-i)) by unfold D; ring]
    exact v
  have h0 : path (firstRow r) 0 = 108 * firstRow r + 146 := by
    norm_num [path,mirror,show 0 < span (firstRow r) by omega,high,mag,band]
  have h1 : path (firstRow r) 1 = 144 * firstRow r + 200 := by
    norm_num [path,mirror,show 1 < span (firstRow r) by omega,high,mag,band]
  rcases (show i = -2 ∨ i = -1 by omega) with h|h
  · subst i
    rw [show (-2:ℤ)+2=0 by decide, h0]
    refine ⟨432*r+85, ?_⟩
    rw [← pow_two, ← bridge₁]
    norm_num [path,low]
  · subst i
    rw [show (-1:ℤ)+1=0 by decide, show (-1:ℤ)+2=1 by decide,h0,h1]
    refine ⟨108*firstRow r+154, ?_⟩
    rw [← pow_two, ← bridge₂]
    norm_num [path,low]


private theorem disjoint {J i j : ℤ} (h : 7 ≤ J) (hi : 0 ≤ i)
    (hi' : i < 216*J+275) (hj : 0 ≤ j) (hj' : j ≤ 2*span J) :
    low i ≠ mirror J j := by
  have h₁ := low_bounds (m:=36*J+46) (by omega) hi (by omega)
  have h₂ := mirror_bounds h hj hj'
  intro e
  rw [e] at h₁
  omega

private theorem path_injective {J i j : ℤ} (h : 7 ≤ J)
    (hi : -216*J-275 ≤ i) (hj : -216*J-275 ≤ j)
    (hi' : i ≤ 2*span J) (hj' : j ≤ 2*span J)
    (he : path J i = path J j) : i = j := by
  unfold path at he
  split_ifs at he
  · have ht := low_inj (m:=36*J+46) (i:=-1-i) (j:=-1-j) (by omega)
      (by omega) (by omega) (by omega) he
    omega
  · exact (disjoint h (i:=-1-i) (j:=j) (by omega) (by omega) (by omega) hj' he).elim
  · exact (disjoint h (i:=-1-j) (j:=i) (by omega) (by omega) (by omega) hi' he.symm).elim
  · exact mirror_inj h (by omega) (by omega) hi' hj' he

private theorem path_bounded {J i : ℤ} (h : 7 ≤ J)
    (hi : -216*J-275 ≤ i) (hi' : i ≤ 2*span J) :
    |path J i| ≤ 216*J+276 := by
  unfold path
  split
  · have h₁ := (low_bounds (m:=36*J+46) (i:=-1-i) (by omega) (by omega) (by omega)).1
    convert h₁ using 1
    ring
  · exact (mirror_bounds h (by omega) hi').1

def J (r : ℕ) := 216*r^2 + 85*r + 7
def radius (r : ℕ) := 216*J r + 276
def length (r : ℕ) := radius r + 20*(J r/3)

def word (r i : ℕ) : ℤ := path (J r) ((i:ℤ)+1-radius r)

theorem length_identity (r : ℕ) :
    162*length r + 1380 + 1080*(J r % 3) = 167*radius r := by
  unfold length radius
  omega

theorem packing (r : ℕ) :
    Set.InjOn (word r) (Set.Ico 0 (length r)) ∧
    (∀ i : ℕ, i < length r → |word r i| ≤ (radius r : ℤ)) ∧
    (∀ i : ℕ, i+2 < length r → IsSquare (D (word r i) (word r (i+1)) (word r (i+2)))) := by
  have hJ : (7:ℤ) ≤ (J r:ℤ) := by unfold J; omega
  have hi : ∀ i : ℕ, i < length r →
      -216*(J r:ℤ)-275 ≤ (i:ℤ)+1-radius r ∧ (i:ℤ)+1-radius r ≤ 2*span (J r) := by
    intro i h
    unfold length radius at h
    unfold radius span
    omega
  refine ⟨?_,?_,?_⟩
  · intro i h j k e
    obtain ⟨a,b⟩ := hi i h.2
    obtain ⟨c,d⟩ := hi j k.2
    have t := path_injective hJ a c b d e
    omega
  · intro i h
    have g := path_bounded hJ (hi i h).1 (hi i h).2
    unfold word
    convert g using 1
    unfold radius
    push_cast
    ring
  · intro i _
    have z := path_valid (r:=(r:ℤ)) (by omega) ((i:ℤ)+1-radius r)
    have e : firstRow r = (J r:ℤ) := by
      unfold firstRow J
      push_cast
      ring
    rw [e] at z
    unfold word
    rw [show ((i+1:ℕ):ℤ)+1-radius r = (i:ℤ)+1-radius r+1 by omega,
      show ((i+2:ℕ):ℤ)+1-radius r = (i:ℤ)+1-radius r+2 by omega]
    exact z

private theorem size_estimate (r : ℕ) :
    167*radius r ≤ 162*length r+3540 := by
  have eq := length_identity r
  rw [← eq]
  have h : J r % 3 ≤ 2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  rw [Nat.add_assoc]
  exact Nat.add_le_add (le_refl _) (Nat.add_le_add (le_refl 1380) (Nat.mul_le_mul_left 1080 h))

private theorem le_radius (r : ℕ) : r ≤ radius r := by
  have h : r ≤ J r := by unfold J; omega
  unfold radius
  omega

/-- The path occupies 167/324 of the signed interval up to a bounded additive
error along an infinite unbounded family of radii. -/
theorem arbitrarily_large (M : ℕ) :
    ∃ N K : ℕ, M ≤ N ∧ 167*N ≤ 162*K+3540 ∧ ∃ a : ℕ → ℤ,
      Set.InjOn a (Set.Ico 0 K) ∧
      (∀ i : ℕ, i < K → |a i| ≤ (N:ℤ)) ∧
      ∀ i : ℕ, i+2 < K → IsSquare (a (i+1)^2-4*a i*a (i+2)) := by
  refine ⟨radius M,length M,?_,?_,word M,packing M⟩
  · exact le_radius M
  · exact size_estimate M


private theorem radius_step (r : ℕ) :
    radius (r+1) = radius r + 432*(216*r) + 65016 := by
  unfold radius J
  ring

private theorem lower_bound (r : ℕ) :
    (216*r)^2 ≤ radius r := by
  unfold radius J
  nlinarith

/-- All sufficiently large radii, with explicit square-root loss. -/
theorem every_radius (N : ℕ) (hN : 1788 ≤ N) :
    ∃ K : ℕ, 167*N ≤ 162*K+3540+167*(432*Nat.sqrt N+65016) ∧ ∃ a : ℕ → ℤ,
      Set.InjOn a (Set.Ico 0 K) ∧
      (∀ i : ℕ, i < K → |a i| ≤ (N:ℤ)) ∧
      ∀ i : ℕ, i+2 < K → IsSquare (a (i+1)^2-4*a i*a (i+2)) := by
  have ht : ∃ t, N < radius t := ⟨N+1, (Nat.lt_succ_self N).trans_le (le_radius _)⟩
  have hf : N < radius (Nat.find ht) := Nat.find_spec ht
  cases he : Nat.find ht with
  | zero =>
    rw [he] at hf
    exact (not_lt_of_ge hN (show N < 1788 by exact hf)).elim
  | succ r =>
    have hl : radius r ≤ N :=
      le_of_not_gt (Nat.find_min ht (show r < Nat.find ht by omega))
    rw [he, radius_step] at hf
    have hs : 216*r ≤ Nat.sqrt N := Nat.le_sqrt'.mpr ((lower_bound r).trans hl)
    have hg : N ≤ radius r+(432*Nat.sqrt N+65016) := by omega
    refine ⟨length r, ?_, word r, (packing r).1, ?_, (packing r).2.2⟩
    · have hi := Nat.mul_le_mul_left 167 hg
      rw [Nat.mul_add] at hi
      exact hi.trans (Nat.add_le_add (size_estimate r) (le_refl _))
    · intro i hi
      exact ((packing r).2.1 i hi).trans (by exact_mod_cast hl)

end SquarePacking514678
#print axioms SquarePacking514678.bridge₁
#print axioms SquarePacking514678.bridge₂
#print axioms SquarePacking514678.packing
#print axioms SquarePacking514678.arbitrarily_large
#print axioms SquarePacking514678.every_radius
