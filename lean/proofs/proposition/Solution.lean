import Target
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
Sorting by counting with a linear number of gates.
The main step turns `m` bits into the unary form of their sum with at most `9 * m` gates. Full
adders pass through the bits in pairs and give one sum bit `s` and half as many carries with
`sum = s + 2 * (sum of the carries)`. The carries are treated by recursion, and the unary form of
`s + 2 * k` follows from the unary form of `k` with two gates per position.
The sorted word is read off from the unary forms of the numbers of symbols that are at most zero
and at most one.
-/

abbrev W := List (Fin 3)
abbrev G := (Fin 3 → Fin 3 → Fin 3) × ℕ × ℕ

/-- All wire values after the gates `gs` on input `x`. -/
def ext (gs : List G) (x : W) : W :=
  gs.foldl (fun w g => w ++ [g.1 (w.getD g.2.1 0) (w.getD g.2.2 0)]) x

theorem ext_append (gs hs : List G) (x : W) : ext (gs ++ hs) x = ext hs (ext gs x) :=
  List.foldl_append

theorem ext_tail (gs : List G) : ∀ x, ∃ t, ext gs x = x ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => exact fun x => ⟨[], by simp [ext], rfl⟩
  | cons g gs ih =>
    intro x
    obtain ⟨t, ht, hl⟩ := ih (x ++ [g.1 (x.getD g.2.1 0) (x.getD g.2.2 0)])
    refine ⟨g.1 (x.getD g.2.1 0) (x.getD g.2.2 0) :: t, ?_, by simp [hl]⟩
    change ext gs (x ++ [g.1 (x.getD g.2.1 0) (x.getD g.2.2 0)]) = _
    rw [ht]
    simp

theorem ext_length (gs : List G) (x : W) : (ext gs x).length = x.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := ext_tail gs x
  rw [ht, List.length_append, hl]

/-- Some wire carries the function `f` on all inputs of length `n` that satisfy `P`. -/
def Has (n : ℕ) (P : W → Prop) (gs : List G) (f : W → Fin 3) : Prop :=
  ∃ j < n + gs.length, ∀ x : W, x.length = n → P x → (ext gs x).getD j 0 = f x

/-- `hs` extends `gs` by at most `k` gates. -/
def Reach (gs : List G) (k : ℕ) (hs : List G) : Prop := ∃ t, hs = gs ++ t ∧ t.length ≤ k

theorem Reach.refl (gs : List G) (k : ℕ) : Reach gs k gs := ⟨[], by simp, by simp⟩

theorem Reach.trans {a b c : List G} {k l : ℕ} (h : Reach a k b) (h' : Reach b l c) :
    Reach a (k + l) c := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  exact ⟨s ++ t, by simp, by simp; omega⟩

theorem Reach.le {a b : List G} {k l : ℕ} (h : Reach a k b) (hl : k ≤ l) : Reach a l b := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨s, rfl, hs.trans hl⟩

variable {n : ℕ} {P : W → Prop}

theorem Has.mono {gs hs : List G} {k : ℕ} {f : W → Fin 3} (h : Has n P gs f)
    (r : Reach gs k hs) : Has n P hs f := by
  obtain ⟨t, rfl, -⟩ := r
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, by simp; omega, fun x hx hp => ?_⟩
  obtain ⟨u, hu, -⟩ := ext_tail t (ext gs x)
  rw [ext_append, hu, List.getD_append _ _ _ _ (by rw [ext_length, hx]; exact hj)]
  exact h x hx hp

theorem Has.congr {gs : List G} {f g : W → Fin 3} (h : Has n P gs f)
    (e : ∀ x : W, x.length = n → P x → f x = g x) : Has n P gs g := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, fun x hx hp => (h x hx hp).trans (e x hx hp)⟩

/-- One more gate. -/
theorem gate {gs : List G} {f g : W → Fin 3} (op : Fin 3 → Fin 3 → Fin 3) (hf : Has n P gs f)
    (hg : Has n P gs g) : ∃ hs, Reach gs 1 hs ∧ Has n P hs (fun x => op (f x) (g x)) := by
  obtain ⟨i, -, hf⟩ := hf
  obtain ⟨j, -, hg⟩ := hg
  refine ⟨gs ++ [(op, i, j)], ⟨_, rfl, le_rfl⟩, n + gs.length, by simp, fun x hx hp => ?_⟩
  rw [ext_append]
  change (ext gs x ++ [op ((ext gs x).getD i 0) ((ext gs x).getD j 0)]).getD _ 0 = _
  rw [hf x hx hp, hg x hx hp, List.getD_append_right _ _ _ _ (by rw [ext_length, hx]),
    ext_length, hx]
  simp

/-- Produce several functions one after another. -/
theorem many {gs : List G} (F : ℕ → W → Fin 3) (k N : ℕ)
    (H : ∀ K hs, Reach gs K hs → ∀ i < N, ∃ hs', Reach hs k hs' ∧ Has n P hs' (F i)) :
    ∃ hs, Reach gs (N * k) hs ∧ ∀ i < N, Has n P hs (F i) := by
  induction N with
  | zero => exact ⟨gs, Reach.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨hs, r, h⟩ := ih fun K hs r i hi => H K hs r i (by omega)
    obtain ⟨hs', r', h'⟩ := H _ hs r N (by omega)
    refine ⟨hs', (r.trans r').le (by rw [Nat.succ_mul]), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (h i hi).mono r'
    · exact h'

/-- A linear bound in terms of `Reach` gives a family of circuits. -/
theorem small_of_reach {f : W → W} (hlen : ∀ x, (f x).length = x.length) (c : ℕ)
    (H : ∀ n, 0 < n → ∀ gs : List G, (∀ i < n, Has n P gs fun x => x.getD i 0) →
      ∃ hs, Reach gs (c * n) hs ∧ ∀ i < n, Has n P hs fun x => (f x).getD i 0) :
    small474 P f := by
  refine ⟨c, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[], [], by simp, rfl, fun x hx _ => ?_⟩
    have : f x = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hx])
    rw [this]
    rfl
  obtain ⟨hs, ⟨t, e, ht⟩, h⟩ := H n hn [] fun i hi => ⟨i, by simpa using hi, fun _ _ _ => rfl⟩
  have hl : hs.length ≤ c * n := by rw [e]; simpa using ht
  choose w _ hw using h
  refine ⟨hs, List.ofFn fun i : Fin n => w i i.2, hl, by simp,
    fun x hx hp => ?_⟩
  change (List.ofFn fun i : Fin n => w i i.2).map (fun j => (ext hs x).getD j 0) = f x
  apply List.ext_getElem
  · simp [hlen, hx]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    have : (ext hs x).getD (w i hi) 0 = (f x).getD i 0 := hw i hi x hx hp
    rw [List.getD_eq_getElem _ _ h2] at this
    simpa using this

/-- A natural number as a symbol. -/
def tr (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by norm_num)⟩

theorem tr_val {k : ℕ} (h : k < 3) : (tr k).val = k := Nat.mod_eq_of_lt h

/-- The running sum bit of the chain of full adders. -/
def sb (a : ℕ → W → ℕ) (h : ℕ) (x : W) : ℕ → ℕ
  | 0 => a (2 * h) x
  | i + 1 => (sb a h x i + a (2 * i) x + a (2 * i + 1) x) % 2

/-- The carries of the chain. -/
def cb (a : ℕ → W → ℕ) (h i : ℕ) (x : W) : ℕ :=
  if i < h then (sb a h x i + a (2 * i) x + a (2 * i + 1) x) / 2 else 0

theorem sb_le {a : ℕ → W → ℕ} (ha : ∀ i x, a i x ≤ 1) (h : ℕ) (x : W) (i : ℕ) :
    sb a h x i ≤ 1 := by
  cases i with
  | zero => exact ha _ _
  | succ i => exact Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))

theorem cb_le {a : ℕ → W → ℕ} (ha : ∀ i x, a i x ≤ 1) (h i : ℕ) (x : W) : cb a h i x ≤ 1 := by
  have h1 := sb_le ha h x i
  have h2 := ha (2 * i) x
  have h3 := ha (2 * i + 1) x
  unfold cb
  split_ifs <;> omega

theorem chain_sum (a : ℕ → W → ℕ) (h : ℕ) (x : W) (k : ℕ) (hk : k ≤ h) :
    sb a h x k + 2 * ∑ i ∈ Finset.range k, cb a h i x =
      a (2 * h) x + ∑ i ∈ Finset.range (2 * k), a i x := by
  induction k with
  | zero => simp [sb]
  | succ k ih =>
    have := ih (by omega)
    have e : cb a h k x = (sb a h x k + a (2 * k) x + a (2 * k + 1) x) / 2 := by
      unfold cb
      split_ifs
      · rfl
      · omega
    rw [Finset.sum_range_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, e, sb]
    omega

/-- The gates of the chain of full adders. -/
theorem chain_reach {a : ℕ → W → ℕ} (ha : ∀ i x, a i x ≤ 1) (h : ℕ) {gs : List G}
    (H : ∀ i, Has n P gs fun x => tr (a i x)) (k : ℕ) (hk : k ≤ h) :
    ∃ hs, Reach gs (3 * k) hs ∧ (Has n P hs fun x => tr (sb a h x k)) ∧
      ∀ i < k, Has n P hs fun x => tr (cb a h i x) := by
  induction k with
  | zero => exact ⟨gs, Reach.refl _ _, H _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨g0, r0, hs, hc⟩ := ih (by omega)
    obtain ⟨g1, r1, h1⟩ := gate (fun u v => tr (u.val + v.val)) hs ((H (2 * k)).mono r0)
    have hy := ((H (2 * k + 1)).mono r0).mono r1
    obtain ⟨g2, r2, h2⟩ := gate (fun u v => tr ((u.val + v.val) % 2)) h1 hy
    obtain ⟨g3, r3, h3⟩ := gate (fun u v => tr ((u.val + v.val) / 2)) (h1.mono r2) (hy.mono r2)
    have val : ∀ x, (tr ((tr (sb a h x k)).val + (tr (a (2 * k) x)).val)).val +
        (tr (a (2 * k + 1) x)).val = sb a h x k + a (2 * k) x + a (2 * k + 1) x := by
      intro x
      have e1 := sb_le ha h x k
      have e2 := ha (2 * k) x
      have e3 := ha (2 * k + 1) x
      rw [tr_val (by omega : sb a h x k < 3), tr_val (by omega : a (2 * k) x < 3),
        tr_val (by omega), tr_val (by omega)]
    refine ⟨g3, (((r0.trans r1).trans r2).trans r3).le (by omega), (h2.mono r3).congr ?_, ?_⟩
    · intro x _ _
      rw [val, sb]
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (((hc i hi).mono r1).mono r2).mono r3
      · refine h3.congr fun x _ _ => ?_
        rw [val, cb]
        split_ifs
        · rfl
        · omega

theorem odd_place (i t s : ℕ) (hs : s ≤ 1) :
    tr (max (tr ((tr (if i < t then 1 else 0)).val * (tr s).val)).val
      (tr (if i + 1 < t then 1 else 0)).val) = tr (if 2 * (i + 1) < s + 2 * t then 1 else 0) := by
  by_cases c1 : i < t
  · by_cases c2 : i + 1 < t
    · have c3 : 2 * (i + 1) < s + 2 * t := by omega
      simp only [c1, c2, c3, ite_true]
      interval_cases s <;> decide
    · have c3 : 2 * (i + 1) < s + 2 * t ↔ s = 1 := by omega
      simp only [c1, c2, c3, ite_true, ite_false]
      interval_cases s <;> decide
  · have c2 : ¬ i + 1 < t := by omega
    have c3 : ¬ 2 * (i + 1) < s + 2 * t := by omega
    simp only [c1, c2, c3, ite_false]
    interval_cases s <;> decide

/-- The unary form of a sum of `m` bits needs at most `9 * m` gates. -/
theorem unary_reach (m : ℕ) : ∀ a : ℕ → W → ℕ, (∀ i x, a i x ≤ 1) → (∀ i x, m ≤ i → a i x = 0) →
    ∀ gs : List G, (∀ i, Has n P gs fun x => tr (a i x)) → ∃ hs, Reach gs (9 * m) hs ∧
      ∀ j, Has n P hs fun x => tr (if j < ∑ i ∈ Finset.range m, a i x then 1 else 0) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha h0 gs H
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨gs, Reach.refl _ _, fun j => (H 0).congr fun x _ _ => ?_⟩
    rw [h0 0 x le_rfl]
    simp
  obtain ⟨h, hh⟩ : ∃ h, m = 2 * h ∨ m = 2 * h + 1 := ⟨m / 2, by omega⟩
  obtain ⟨g1, r1, hs, hc⟩ := chain_reach ha h H h le_rfl
  have hc' : ∀ i, Has n P g1 fun x => tr (cb a h i x) := by
    intro i
    by_cases hi : i < h
    · exact hc i hi
    · refine ((H m).mono r1).congr fun x _ _ => ?_
      rw [h0 m x le_rfl, cb]
      split_ifs
      rfl
  obtain ⟨g2, r2, hu⟩ := ih h (by omega) (cb a h) (cb_le ha h)
    (fun i x hi => by unfold cb; split_ifs <;> omega) g1 hc'
  have hsum : ∀ x, ∑ i ∈ Finset.range m, a i x =
      sb a h x h + 2 * ∑ i ∈ Finset.range h, cb a h i x := by
    intro x
    rw [chain_sum a h x h le_rfl]
    rcases hh with rfl | rfl
    · rw [h0 (2 * h) x le_rfl, zero_add]
    · rw [Finset.sum_range_succ, add_comm]
  have hs2 := hs.mono r2
  obtain ⟨g3, r3, h3⟩ := many (n := n) (P := P) (gs := g2)
    (fun i x => tr (if 2 * i < ∑ i ∈ Finset.range m, a i x then 1 else 0)) 2 (h + 1)
    fun K hs r i _ => by
      rcases i with _ | i
      · obtain ⟨g', r', h'⟩ := gate (fun u v => tr (max u.val v.val)) ((hu 0).mono r) (hs2.mono r)
        refine ⟨g', r'.le (by norm_num), h'.congr fun x _ _ => ?_⟩
        have e := sb_le ha h x h
        rw [hsum x, tr_val (by split_ifs <;> norm_num), tr_val (by omega)]
        congr 1
        split_ifs <;> omega
      · obtain ⟨g', r', h'⟩ := gate (fun u v => tr (u.val * v.val)) ((hu i).mono r) (hs2.mono r)
        obtain ⟨g'', r'', h''⟩ := gate (fun u v => tr (max u.val v.val)) h'
          (((hu (i + 1)).mono r).mono r')
        refine ⟨g'', r'.trans r'', h''.congr fun x _ _ => ?_⟩
        rw [hsum x]
        exact odd_place _ _ _ (sb_le ha h x h)
  refine ⟨g3, ((r1.trans r2).trans r3).le (by omega), fun j => ?_⟩
  obtain ⟨i, rfl | rfl⟩ : ∃ i, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega⟩
  · by_cases hi : i < h + 1
    · exact h3 i hi
    · refine ((((H m).mono r1).mono r2).mono r3).congr fun x _ _ => ?_
      have e : ∑ i ∈ Finset.range m, a i x ≤ m := by
        calc ∑ i ∈ Finset.range m, a i x ≤ ∑ _i ∈ Finset.range m, 1 :=
              Finset.sum_le_sum fun i _ => ha i x
          _ = m := by simp
      rw [h0 m x le_rfl, ite_eq_right (by omega)]
  · refine ((hu i).mono r3).congr fun x _ _ => ?_
    have e := sb_le ha h x h
    rw [hsum x]
    congr 1
    split_ifs <;> omega

theorem count_sum (p : Fin 3 → Bool) (x : W) :
    ∑ i ∈ Finset.range x.length, (if i < x.length ∧ p (x.getD i 0) then 1 else 0) =
      x.countP p := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.countP_cons, ← ih]
    simp

/-- The unary form of the number of symbols with a given property. -/
theorem count_reach (p : Fin 3 → Bool) (hn : 0 < n) {gs : List G}
    (h : ∀ i < n, Has n P gs fun x => x.getD i 0) :
    ∃ hs, Reach gs (10 * n + 1) hs ∧
      ∀ j, Has n P hs fun x => tr (if j < x.countP p then 1 else 0) := by
  obtain ⟨g1, r1, h1⟩ := many (n := n) (P := P) (gs := gs)
    (fun i x => tr (if p (x.getD i 0) then 1 else 0)) 1 n
    fun K hs r i hi => gate (fun u _ => tr (if p u then 1 else 0)) ((h i hi).mono r) ((h i hi).mono r)
  obtain ⟨g2, r2, h2⟩ := gate (fun _ _ => tr 0) (h1 0 hn) (h1 0 hn)
  obtain ⟨g3, r3, h3⟩ := unary_reach (n := n) (P := P) n
    (fun i x => if i < n ∧ p (x.getD i 0) then 1 else 0) (fun i x => by split_ifs <;> norm_num)
    (fun i x hi => by simp [Nat.not_lt.2 hi]) g2 fun i => by
      by_cases hi : i < n
      · refine ((h1 i hi).mono r2).congr fun x _ _ => ?_
        simp [hi]
      · refine h2.congr fun x _ _ => ?_
        simp [hi]
  refine ⟨g3, ((r1.trans r2).trans r3).le (by omega), fun j => (h3 j).congr fun x hx _ => ?_⟩
  subst hx
  rw [count_sum]

theorem flag_length (x : W) : (flag474 x).length = x.length := by
  unfold flag474
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.length_append, List.length_replicate] at ih ⊢
    fin_cases a <;> simp <;> omega

theorem flag_get (x : W) (i : ℕ) (hi : i < x.length) : (flag474 x).getD i 0 =
    if i < x.countP (fun a => a = 0) then 0 else if i < x.countP (fun a => a ≠ 2) then 1 else 2 := by
  have h1 : x.countP (fun a => a = 0) = x.count 0 := by
    rw [List.count]
    congr 1
  have h2 : x.countP (fun a => a ≠ 2) = x.count 0 + x.count 1 := by
    clear hi h1
    induction x with
    | nil => rfl
    | cons a x ih => fin_cases a <;> simp at ih ⊢ <;> omega
  have hl := flag_length x
  rw [flag474, List.length_append, List.length_append, List.length_replicate, List.length_replicate,
    List.length_replicate] at hl
  rw [h1, h2, flag474]
  split_ifs with c1 c2
  · rw [List.append_assoc, List.getD_append _ _ _ _ (by simpa using c1)]
    simp [c1]
  · rw [List.getD_append _ _ _ _ (by simpa using c2),
      List.getD_append_right _ _ _ _ (by simpa using c1),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  · rw [List.getD_append_right _ _ _ _ (by simpa using c2),
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

theorem flag : small474 (fun _ => True) flag474 := by
  refine small_of_reach flag_length 23 fun n hn gs h => ?_
  obtain ⟨g1, r1, h1⟩ := count_reach (P := fun _ => True) (fun a => a = 0) hn h
  obtain ⟨g2, r2, h2⟩ := count_reach (P := fun _ => True) (fun a => a ≠ 2) hn
    fun i hi => (h i hi).mono r1
  obtain ⟨g3, r3, h3⟩ := many (n := n) (P := fun _ => True) (gs := g2)
    (fun i x => (flag474 x).getD i 0) 1 n fun K hs r i hi => by
      obtain ⟨g', r', h'⟩ := gate (fun u v => if u = 1 then 0 else if v = 1 then 1 else 2)
        (((h1 i).mono r2).mono r) ((h2 i).mono r)
      refine ⟨g', r', h'.congr fun x hx _ => ?_⟩
      rw [flag_get x i (by omega)]
      split_ifs <;> first | rfl | simp_all [tr]
  exact ⟨g3, ((r1.trans r2).trans r3).le (by omega), h3⟩

theorem wishpool_solution : wishpool_target_prop := flag
