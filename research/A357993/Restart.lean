import Mathlib

-- Greedy permutation definitions as in the official statement.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a357993.lean
-- LocalCounting below records the counting input from @mariebks,
-- board notes 2399223, 2399237, 2399798 on OEIS A357993 (via LTS Wiki).
namespace A357993Restart

open Finset

def Unused (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i ∈ Finset.Icc 1 n, a i ≠ m

noncomputable def unusedBelow (a : ℕ → ℕ) (n m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter (Unused a n)).card

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

def Rule (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
    unusedBelow a n (a (n+1)) + 1 = wt (a n)

noncomputable def H (a : ℕ → ℕ) (Y t : ℕ) := unusedBelow a t (Y+1)
noncomputable def rank (a : ℕ → ℕ) (t : ℕ) := unusedBelow a (t-1) (a t) + 1

private lemma split_wt (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  by_cases hn : n = 0
  · simp [hn]
  unfold wt
  rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn), List.sum_cons]

private lemma wt_succ (n : ℕ) : wt (n+1) ≤ 1 + wt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    have h := ih (n/2) (by omega)
    rw [split_wt (n+1), split_wt n]
    by_cases hj : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega]
      omega
    · rw [show (n+1)/2 = n/2+1 by omega]
      omega

private lemma wt_shift (u n : ℕ) : wt (2^u + n) ≤ 1 + wt n := by
  induction u generalizing n with
  | zero => simpa only [pow_zero, add_comm 1 n] using wt_succ n
  | succ u ih =>
    rw [split_wt (2^(u+1)+n), split_wt n, pow_succ,
      show (2^u * 2+n)/2 = 2^u+n/2 by omega,
      show (2^u * 2+n)%2 = n%2 by omega]
    have h := ih (n/2)
    omega

private lemma wt_power (u : ℕ) : wt (2^u) ≤ 1 := by
  simpa [wt] using wt_shift u 0

private lemma wt_bound {n b : ℕ} (hn : n < 2^b) : wt n ≤ b := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at hn
    have hn' : n = 0 := by omega
    simp [hn', wt]
  | succ b ih =>
    rw [pow_succ] at hn
    have h := ih (n := n/2) (by omega)
    rw [split_wt n]
    omega

private lemma wt_strict {n b : ℕ} (hn : n + 1 < 2^(b+1)) : wt n ≤ b := by
  induction b generalizing n with
  | zero =>
    have hn' : n = 0 := by norm_num at hn; omega
    simp [hn', wt]
  | succ b ih =>
    rw [pow_succ] at hn
    rw [split_wt n]
    by_cases h : n % 2 = 0
    · have hh := wt_bound (n:=n/2) (b:=b+1) (by omega)
      omega
    · have hh := ih (n:=n/2) (by omega)
      omega

private lemma rank_wt {a : ℕ → ℕ} (ha : Rule a) {t : ℕ} (ht : 1 < t) :
    rank a t = wt (a (t-1)) := by
  have h := (ha.2 (t-1) (by omega)).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at h
  exact h

private lemma step_bound (a : ℕ → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    a t < t + rank a t := by
  classical
  let F := (range (a t)).filter (Unused a (t-1))
  let G := (Icc 1 (t-1)).image a
  have hs : range (a t) ⊆ insert 0 (F ∪ G) := by
    intro x hx
    by_cases h0 : x = 0
    · exact mem_insert.mpr (.inl h0)
    apply mem_insert.mpr
    right
    by_cases hm : x ∈ G
    · exact mem_union.mpr (.inr hm)
    apply mem_union.mpr
    left
    refine mem_filter.mpr ⟨hx, Nat.pos_of_ne_zero h0, ?_⟩
    intro i hi he
    exact hm (mem_image.mpr ⟨i,hi,he⟩)
  have h := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_range] at h
  have hu := card_union_le F G
  have hg : G.card ≤ t - 1 := by
    have hi : G.card ≤ (Icc 1 (t-1)).card := card_image_le
    rw [Nat.card_Icc] at hi
    omega
  change a t < t + (F.card+1)
  omega

private lemma global_rank {a : ℕ → ℕ} (ha : Rule a) {e : ℕ} (he : 1 ≤ e)
    {t : ℕ} (ht : 1 ≤ t) (hm : t + e < 2^(e+1)) : rank a t ≤ e := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t = 1
    · subst t
      have hh : rank a 1 = 1 := by simp [rank, ha.1, unusedBelow, Unused]
      omega
    have hr := ih (t-1) (by omega) (by omega) (by omega)
    have hh := step_bound a (t:=t-1) (by omega)
    rw [rank_wt ha (by omega)]
    exact wt_strict (by omega)

private lemma unused_earlier {a : ℕ → ℕ} {s t x : ℕ} (hst : s ≤ t)
    (hu : Unused a t x) : Unused a s x := by
  refine ⟨hu.1,fun i hi => hu.2 i ?_⟩
  rw [mem_Icc] at hi ⊢
  omega

private lemma extra_hole {a : ℕ → ℕ} {y z s t x : ℕ}
    (hyz : y ≤ z) (hst : s ≤ t) (hu : Unused a s x) (hx : x ≤ z)
    (habs : x > y ∨ ¬Unused a t x) : H a y t < H a z s := by
  classical
  unfold H unusedBelow
  apply card_lt_card
  constructor
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_filter.mp hm
    rw [mem_range] at h1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), unused_earlier hst h2⟩
  · intro h
    obtain ⟨h1,h2⟩ := mem_filter.mp (h (mem_filter.mpr
      ⟨mem_range.mpr (by omega : x < z+1), hu⟩))
    rw [mem_range] at h1
    rcases habs with h3|h3
    · omega
    · exact h3 h2

private lemma beyond_rank {a : ℕ → ℕ} {Y t T : ℕ} (ht : t ≤ T) (hv : Y < a t) :
    H a Y T < rank a t := by
  classical
  apply Nat.lt_succ_of_le
  unfold H unusedBelow
  apply card_le_card
  intro m hm
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  rw [mem_range] at h1
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), unused_earlier (by omega) h2⟩

/-- Ordinary indices for the shifted windows of the two counting estimates.
The start is Y-E-δ and the final index is Y+3P-δ. -/
def Window (a : ℕ → ℕ) (Y E P δ : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ Y-E-δ → a i ≤ Y) ∧
  (∀ i, Y-E-δ < i → i ≤ Y+3*P-δ → rank a i ≤ E+δ)

/-- Only the local counting estimates are assumed. -/
def LocalCounting (a : ℕ → ℕ) : Prop :=
  ∀ (Y E P δ : ℕ), 0 < Y → 128 ≤ E → 2*E < P → P ≤ 4*E →
    (∃ b : ℕ, P = 2^b) → δ ≤ 1 → wt Y ≤ 1+δ → Window a Y E P δ →
    H a Y (Y+3*P/2-1-δ) ≤ 2+δ ∧ H a Y (Y+3*P-δ) ≤ 1+δ

/-- Restart the counting lemma at the second boundary with a logarithmic rank cap. -/
theorem restart {a : ℕ → ℕ} (ha : Rule a) (count : LocalCounting a)
    {e y P b B R : ℕ} (hy : ∃ u : ℕ, y = 2^u)
    (he : 128 ≤ e) (hp : 2*e < P) (hp' : P ≤ 4*e) (hpb : P = 2^b)
    (hb : 128 ≤ B) (hbs : b+3 ≤ B) (hr : 2*B < R) (hr' : R ≤ 4*B)
    (hrp : ∃ c : ℕ, R = 2^c) (hshort : 3*R ≤ P)
    (hlarge : y+3*P+e < 2^(e+1)) :
    H a y (y+2*P+3*R) ≤ 1 := by
  obtain ⟨u,hyu⟩ := hy
  have hy0 : 0 < y := by rw [hyu]; positivity
  have cap : ∀ i, 1 ≤ i → i ≤ y+3*P → rank a i ≤ e := by
    intro i h1 h2
    exact global_rank ha (by omega) h1 (by omega)
  have hw : Window a y e P 0 := by
    constructor
    · intro i h1 h2
      have hc := cap i h1 (by omega)
      have hh := step_bound a h1
      omega
    · intro i h1 h2
      exact cap i (by omega) (by omega)
  have hf := (count y e P 0 hy0 he hp hp' ⟨b,hpb⟩ (by decide)
    (by rw [hyu]; exact wt_power u) hw).1
  let t := y+3*P/2-1
  let T := y+2*P+3*R
  let Z := y+2*P
  change H a y t ≤ 2 at hf
  change H a y T ≤ 1
  by_contra! h
  have upper : ∀ i, t < i → i ≤ T → y < a i := by
    intro i hi hi'
    by_contra! hiy
    have hnew := (ha.2 (i-1) (by unfold t at hi; omega)).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hnew
    have h1 := unused_earlier (s:=t) (by omega) hnew
    have h2 : ¬Unused a T (a i) :=
      fun hu => hu.2 i (mem_Icc.mpr (by omega)) rfl
    have hlt := extra_hole (le_refl y) (by omega : t ≤ T) h1 hiy (.inr h2)
    omega
  have shortCap : ∀ i, t+1 < i → i ≤ T → rank a i ≤ B := by
    intro i h1 h2
    have hup := upper (i-1) (by omega) (by omega)
    have hbound := step_bound a (t:=i-1) (by omega)
    have hc := cap (i-1) (by omega) (by unfold T at h2; omega)
    have hpow : 2^(b+2) = 4*P := by rw [pow_add,hpb]; ring
    have hj : a (i-1)-y < 2^(b+2) := by rw [hpow]; unfold T at h2; omega
    have hwt := wt_bound hj
    have hsh := wt_shift u (a (i-1)-y)
    rw [← hyu, Nat.add_sub_of_le (by omega)] at hsh
    rw [rank_wt ha (by omega)]
    omega
  have early : ∀ i, 1 ≤ i → i ≤ t+1 → a i < Z := by
    intro i h1 h2
    have hc := cap i h1 (by unfold t at h2; omega)
    have hh := step_bound a h1
    unfold t at h2
    unfold Z
    omega
  have hzwt : wt Z ≤ 2 := by
    have hsh := wt_shift u (2*P)
    have hpow : 2*P = 2^(b+1) := by rw [pow_succ,hpb,mul_comm]
    have hs : wt (2*P) ≤ 1 := by rw [hpow]; exact wt_power _
    rw [← hyu] at hsh
    unfold Z
    omega
  have hz : Unused a (T-1) Z := by
    refine ⟨by unfold Z; omega,?_⟩
    intro i hi hei
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    by_cases h3 : i ≤ t+1
    · exact (early i h1 h3).ne hei
    have h4 := upper (i+1) (by omega) (by unfold T at h2 ⊢; omega)
    have hrk := beyond_rank (T:=T) (by unfold T at h2 ⊢; omega) h4
    rw [rank_wt ha (by omega), Nat.add_sub_cancel, hei] at hrk
    omega
  have hw' : Window a Z B R 1 := by
    constructor
    · intro i h1 h2
      by_cases h3 : i ≤ t+1
      · exact (early i h1 h3).le
      have hs := shortCap i (by omega) (by unfold Z at h2; unfold T; omega)
      have hh := step_bound a h1
      omega
    · intro i h1 h2
      have ht : t+1 < i := by unfold t; unfold Z at h1; omega
      have hc := shortCap i ht (by unfold Z at h2; unfold T; omega)
      omega
  have hs := (count Z B R 1 (by unfold Z; omega) hb hr hr' hrp (by decide)
    hzwt hw').2
  change H a Z (T-1) ≤ 2 at hs
  have hzz : y < Z := by unfold Z; omega
  have hcontra := extra_hole hzz.le (Nat.sub_le T 1) hz (le_refl Z) (.inl hzz)
  omega

#print axioms restart

private lemma pow_of_weight {n : ℕ} (h : wt n ≤ 1) (hn : 0 < n) :
    wt n = 1 ∧ ∃ u : ℕ, n = 2^u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [split_wt n] at h ⊢
    by_cases h2 : n/2 = 0
    · have h1 : n = 1 := by omega
      exact ⟨by simp [h1,wt],0,by omega⟩
    obtain ⟨hwt,u,hu⟩ := ih (n/2) (by omega) (by omega) (by omega)
    exact ⟨by omega,u+1,by rw [pow_succ]; omega⟩

private lemma only_hole {a : ℕ → ℕ} {Y t x : ℕ}
    (hc : H a Y t ≤ 1) (hx : x ≤ Y) (hu : Unused a t x) :
    ∀ z ≤ Y, Unused a t z → z = x := by
  classical
  intro z hz huz
  by_contra h
  have hs : ({z,x}:Finset ℕ) ⊆ (range (Y+1)).filter (Unused a t) := by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega),huz⟩
    rw [mem_singleton] at hr
    subst r
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩
  have hl := (card_le_card hs).trans hc
  simp [h] at hl

private lemma rank_one {a : ℕ → ℕ} {i : ℕ}
    (h : ∀ z, z < a i → ¬Unused a (i-1) z) : rank a i = 1 := by
  classical
  have hs : (range (a i)).filter (Unused a (i-1)) = ∅ := by
    ext x
    simp
    exact h x
  simp [rank,unusedBelow,hs]

private lemma fresh {a : ℕ → ℕ} (ha : Rule a) {i : ℕ} (hi : 1 < i) :
    Unused a (i-1) (a i) := by
  have h := (ha.2 (i-1) (by omega)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
  exact h

private lemma half_bound {e x : ℕ} (hp : ∃ u : ℕ, x = 2^u)
    (hx : x < 2^e) : x ≤ 2^e/2 := by
  obtain ⟨u,rfl⟩ := hp
  have hu : u < e := by
    by_contra! h
    exact hx.not_ge (Nat.pow_le_pow_right (by decide) h)
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show u+1 ≤ e by omega)
  rw [pow_succ] at h
  omega

/-- A single remaining hole at each power cutoff forces the power itself to
have occurred. This uses two successive requests of rank one. -/
theorem hit_of_holes {a : ℕ → ℕ} (ha : Rule a) {e L : ℕ} (he : 1 ≤ e)
    (hgap : 2^e/2 + L + e + 5 < 2^e)
    (small : 2^e + L + e < 2^(e+1))
    (hall : ∀ y ≤ 2^e, (∃ u : ℕ, y = 2^u) → H a y (y+L) ≤ 1) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = 2^e ∧ i ≤ 2^e+L := by
  classical
  let X := 2^e
  let T := X+L
  change X/2+L+e+5 < X at hgap
  change T+e < 2^(e+1) at small
  by_contra hnone
  have hu : Unused a T X := by
    refine ⟨by omega,?_⟩
    intro i hi hei
    exact hnone ⟨i,(mem_Icc.mp hi).1,hei,(mem_Icc.mp hi).2⟩
  have used : ∀ z, 1 ≤ z → z < X → ∃ i ∈ Icc 1 T, a i = z := by
    intro z h1 hz
    by_contra! h
    have hre := only_hole (hall X le_rfl ⟨e,rfl⟩) le_rfl hu z hz.le ⟨h1,h⟩
    omega
  obtain ⟨j,hj,haj⟩ := used (X-1) (by omega) (by omega)
  let F := (Icc 1 T).filter fun i => a i < X
  have hfj : j ∈ F := mem_filter.mpr ⟨hj,by omega⟩
  let m := F.max' ⟨j,hfj⟩
  have hjm : j ≤ m := le_max' F _ hfj
  have hmem : m ∈ F := max'_mem _ _
  obtain ⟨hm,hax⟩ := mem_filter.mp hmem
  have hmt := (mem_Icc.mp hm).2
  obtain ⟨hj1,hjt⟩ := mem_Icc.mp hj
  have hjb := global_rank ha he hj1 (by omega)
  have hstep := step_bound a hj1
  have hlate : X/2+L+2 < m := by omega
  have hr : rank a m = 1 := by
    apply rank_one
    intro z hz hzu
    obtain ⟨i,hi,hai⟩ := used z hzu.1 (by omega)
    have hle : i ≤ m := le_max' F _ (mem_filter.mpr ⟨hi,by omega⟩)
    have hne : i ≠ m := by intro heq; subst i; omega
    exact hzu.2 i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by omega⟩) hai
  have old : ∀ i, 1 ≤ i → i ≤ T → wt (a i) = 1 →
      a i ≤ X/2 ∧ ∃ u : ℕ, a i = 2^u := by
    intro i h1 h2 hw
    have hcap := global_rank ha he h1 (by omega)
    have hb := step_bound a h1
    have hp := (pow_of_weight hw.le (by
      by_contra! h0
      have : a i = 0 := by omega
      simp [this,wt] at hw)).2
    have hlt : a i < 2^(e+1) := by omega
    have hmid := half_bound hp hlt
    rw [pow_succ] at hmid
    have hne := hu.2 i (mem_Icc.mpr ⟨h1,h2⟩)
    change a i ≤ X*2/2 at hmid
    exact ⟨half_bound hp (by change a i < X; omega),hp⟩
  rw [rank_wt ha (by omega)] at hr
  obtain ⟨h1,p1⟩ := old (m-1) (by omega) (by omega) hr
  have fu := fresh ha (i:=m-1) (by omega)
  have fv := fresh ha (i:=m-2) (by omega)
  have hz : ∀ y, y ≤ X/2 → (∃ u : ℕ, y = 2^u) → H a y (y+L) ≤ 1 :=
    fun y hy hp => hall y (by change y ≤ X; omega) hp
  have hr' : rank a (m-1) = 1 := by
    apply rank_one
    intro z hzs hzu
    have heq := only_hole (hz _ h1 p1) le_rfl (unused_earlier (by omega) fu)
      z hzs.le (unused_earlier (by omega) hzu)
    omega
  rw [rank_wt ha (by omega),Nat.sub_sub,show 1+1=2 by rfl] at hr'
  obtain ⟨h2,p2⟩ := old (m-2) (by omega) (by omega) hr'
  have hne := fu.2 (m-2) (mem_Icc.mpr (by omega))
  rcases le_total (a (m-1)) (a (m-2)) with h|h
  · exact hne (only_hole (hz _ h2 p2) le_rfl (unused_earlier (by omega) fv)
      _ h (unused_earlier (by omega) fu)).symm
  · exact hne (only_hole (hz _ h1 p1) le_rfl (unused_earlier (by omega) fu)
      _ h (unused_earlier (by omega) fv))

#print axioms hit_of_holes
private lemma pow_sep {n : ℕ} (hn : 12 ≤ n) : 32*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- The explicit improvement is conditional only on the original sequence
rule and the two earlier local counts. -/
theorem uniform_delay {a : ℕ → ℕ} (ha : Rule a) (count : LocalCounting a)
    (e : ℕ) (he : 1024 ≤ e) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = 2^e ∧ i ≤ 2^e+8*e+12*max 128 (Nat.log 2 (2*e)+4) := by
  let b := Nat.log 2 (2*e)+1
  let P := 2^b
  let B := max 128 (b+3)
  let c := Nat.log 2 (2*B)+1
  let R := 2^c
  have hp : 2*e < P := Nat.lt_pow_succ_log_self (by decide) _
  have hp' : P ≤ 4*e := by
    unfold P b
    rw [pow_succ]
    have h := Nat.pow_log_le_self 2 (x:=2*e) (by omega)
    omega
  have hb : 128 ≤ B := le_max_left _ _
  have hbs : b+3 ≤ B := le_max_right _ _
  have hr : 2*B < R := Nat.lt_pow_succ_log_self (by decide) _
  have hr' : R ≤ 4*B := by
    unfold R c
    rw [pow_succ]
    have h := Nat.pow_log_le_self 2 (x:=2*B) (by omega)
    omega
  have h12 : 12 ≤ b := by
    by_contra! h
    have hh : P ≤ 2048 := Nat.pow_le_pow_right (n:=2) (i:=b) (j:=11) (by decide) (by omega)
    omega
  have hshort : 3*R ≤ P := by
    have h : 32*b ≤ P := pow_sep h12
    unfold B at *
    omega
  have hwidth := pow_sep (n:=e) (by omega)
  have hl : 2^e+3*P+e < 2^(e+1) := by rw [pow_succ]; omega
  have hall : ∀ y ≤ 2^e, (∃ u : ℕ, y = 2^u) → H a y (y+(2*P+3*R)) ≤ 1 := by
    intro y hy hy'
    rw [← add_assoc]
    exact restart ha count hy' (show 128 ≤ e by omega) hp hp' rfl hb hbs hr hr'
      ⟨c,rfl⟩ hshort (by omega)
  obtain ⟨i,h1,h2,h3⟩ := hit_of_holes ha (show 1 ≤ e by omega) (L:=2*P+3*R)
    (by omega) (by omega) hall
  refine ⟨i,h1,h2,?_⟩
  change i ≤ 2^e+8*e+12*B
  omega

#print axioms uniform_delay
end A357993Restart


