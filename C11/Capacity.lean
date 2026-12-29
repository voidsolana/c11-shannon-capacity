import C11.Final
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! From a code with free places to the capacity.

`final` gives partial words over the pool blocks, pairwise apart, of total weight above 1 at the rate `T` per block.
Filling the free places and everything after them with shorter sets gives sets of pool words of every length `k` with at
least `T^k / T^e` words (`seq`). The 17 blocks of `OUT` are not in the pool and are apart from every pool block and from
each other. Words on `N` blocks that put a pool word on a set `K` of places and an `OUT` block on every other place are
pairwise apart, so there are at least `(T + 17)^N / T^e` of them (Shannon). Hence `T + 17 ≤ Θ(C₁₁)^3`. -/

set_option maxRecDepth 10000

namespace C11

/-! ### The capacity of the 11-cycle -/

/-- Equal or neighbours in the 11-cycle. -/
def adjC11 (a b : Fin 11) : Prop := a = b ∨ (a.val + 1) % 11 = b.val ∨ (b.val + 1) % 11 = a.val

instance (a b : Fin 11) : Decidable (adjC11 a b) := by unfold adjC11; infer_instance

/-- `adjC11` is Mathlib's cycle graph on 11 vertices, with equality added. -/
theorem adjC11_iff (a b : Fin 11) : adjC11 a b ↔ a = b ∨ (SimpleGraph.cycleGraph 11).Adj a b := by
  revert a b; decide

theorem adjC11_refl (a : Fin 11) : adjC11 a a := Or.inl rfl

/-- Adjacency in the `n`-fold strong product of the 11-cycle. -/
def StrongAdj {n : ℕ} (u v : Fin n → Fin 11) : Prop := u ≠ v ∧ ∀ i, adjC11 (u i) (v i)

def IsIndepSet (n : ℕ) (S : Finset (Fin n → Fin 11)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ StrongAdj u v

/-- The independence number of the `n`-fold strong product. -/
noncomputable def maxIndepSet (n : ℕ) : ℕ := sSup {k | ∃ S : Finset (Fin n → Fin 11), IsIndepSet n S ∧ S.card = k}

/-- Shannon capacity of the 11-cycle: the supremum over `n ≥ 1` of the `n`-th root of `maxIndepSet n`. -/
noncomputable def shannonCapacityC11 : ℝ := ⨆ n : ℕ+, (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)

theorem card_le_pow {n : ℕ} (S : Finset (Fin n → Fin 11)) : S.card ≤ 11 ^ n := by
  calc S.card ≤ Fintype.card (Fin n → Fin 11) := Finset.card_le_univ S
    _ = 11 ^ n := by simp

theorem maxIndepSet_le_pow (n : ℕ) : maxIndepSet n ≤ 11 ^ n := by
  refine csSup_le ⟨0, ∅, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩ ?_
  rintro k ⟨S, _, rfl⟩
  exact card_le_pow S

theorem card_le_maxIndepSet {n : ℕ} {S : Finset (Fin n → Fin 11)} (hS : IsIndepSet n S) : S.card ≤ maxIndepSet n := by
  refine le_csSup ⟨11 ^ n, ?_⟩ ⟨S, hS, rfl⟩
  rintro k ⟨T, _, rfl⟩
  exact card_le_pow T

theorem capacity_bddAbove : BddAbove (Set.range fun n : ℕ+ => (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹)) := by
  refine ⟨11, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn : (0 : ℝ) < (n.val : ℝ) := Nat.cast_pos.mpr n.pos
  have h1 : (maxIndepSet n.val : ℝ) ^ ((n.val : ℝ)⁻¹) ≤ ((11 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast maxIndepSet_le_pow n.val) (inv_nonneg.mpr hn.le)
  have h2 : ((11 : ℝ) ^ n.val) ^ ((n.val : ℝ)⁻¹) = 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn.ne', Real.rpow_one]
  exact h1.trans h2.le

/-! ### Pool words of every length -/

/-- A pool block. -/
abbrev Ltr := {x : ℕ // x ∈ POOL}

def Far {k : ℕ} (u v : Fin k → ℕ) : Prop := ∃ i, clash (u i) (v i) = false

/-- Two block words are apart: some place holds blocks that are not confusable. -/
def Apart : List ℕ → List ℕ → Prop
  | x :: u, y :: v => clash x y = false ∨ Apart u v
  | _, _ => False

theorem Apart.far : ∀ {u v : List ℕ}, Apart u v → ∃ i, ∃ h : i < u.length, ∃ h' : i < v.length, clash u[i] v[i] = false
  | x :: u, y :: v, h => by
    rcases h with h | h
    · exact ⟨0, by simp, by simp, h⟩
    · obtain ⟨i, h1, h2, h3⟩ := Apart.far h
      exact ⟨i + 1, by simpa using h1, by simpa using h2, by simpa using h3⟩
  | [], _, h => by simp [Apart] at h
  | _ :: _, [], h => by simp [Apart] at h

theorem clash_refl (x : ℕ) : clash x x = true := by simp [clash, near]

/-- Every pair of different words is apart. -/
def LIndep (k : ℕ) (S : Finset (Fin k → Ltr)) : Prop := ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Far (fun i => (u i).1) fun i => (v i).1

/-- Lists of pool words of one length, pairwise apart. -/
def LL (k m : ℕ) : Prop := ∃ S : List (List ℕ), S.length = m ∧ (∀ u ∈ S, u.length = k ∧ ∀ x ∈ u, x ∈ POOL) ∧ S.Pairwise Apart

/-- Put the letters of `w` on the free places of `u`, the rest of `w` behind. -/
def fill : List (Option ℕ) → List ℕ → List ℕ
  | [], w => w
  | some a :: u, w => a :: fill u w
  | none :: u, x :: w => x :: fill u w
  | none :: _, [] => []

theorem spec_le : ∀ u : List (Option ℕ), spec u ≤ u.length
  | [] => by simp [spec]
  | none :: u => by simp only [spec, List.length_cons]; have := spec_le u; omega
  | some _ :: u => by simp only [spec, List.length_cons]; have := spec_le u; omega

theorem fill_length : ∀ (u : List (Option ℕ)) (w : List ℕ), u.length ≤ w.length + spec u →
    (fill u w).length = w.length + spec u
  | [], w, _ => by simp [fill, spec]
  | some a :: u, w, h => by
    simp only [List.length_cons, spec] at h
    simp only [fill, spec, List.length_cons, fill_length u w (by omega)]
    omega
  | none :: u, x :: w, h => by
    simp only [List.length_cons, spec] at h
    simp only [fill, spec, List.length_cons, fill_length u w (by omega)]
    omega
  | none :: u, [], h => by
    have := spec_le u
    simp only [List.length_cons, List.length_nil, spec] at h
    omega

theorem fill_mem {P : List ℕ} : ∀ (u : List (Option ℕ)) (w : List ℕ), (∀ x, some x ∈ u → x ∈ P) → (∀ x ∈ w, x ∈ P) →
    ∀ x ∈ fill u w, x ∈ P
  | [], _, _, hw => hw
  | some a :: u, w, hu, hw => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu _ (by simp)
    · exact fill_mem u w (fun y hy => hu y (by simp [hy])) hw x hx
  | none :: u, y :: w, hu, hw => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hw _ (by simp)
    · exact fill_mem u w (fun z hz => hu z (by simp [hz])) (fun z hz => hw z (by simp [hz])) x hx
  | none :: _, [], _, _ => by simp [fill]

/-- Same partial word, different fillings. -/
theorem fill_apart_same : ∀ (u : List (Option ℕ)) {w w' : List ℕ}, u.length ≤ w.length + spec u → w.length = w'.length →
    Apart w w' → Apart (fill u w) (fill u w')
  | [], _, _, _, _, h => h
  | some a :: u, w, w', hl, he, h => by
    simp only [List.length_cons, spec] at hl
    exact Or.inr (fill_apart_same u (by omega) he h)
  | none :: u, x :: w, y :: w', hl, he, h => by
    simp only [List.length_cons, spec] at hl he
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (fill_apart_same u (by omega) (by omega) h)
  | none :: _, [], _, _, _, h => by simp [Apart] at h
  | none :: _, _ :: _, [], _, _, h => by simp [Apart] at h

/-- Different partial words, any fillings that reach the end. -/
theorem fill_apart : ∀ {u v : List (Option ℕ)} {w w' : List ℕ}, u.length ≤ w.length + spec u →
    v.length ≤ w'.length + spec v → PApart u v → Apart (fill u w) (fill v w')
  | x :: u, y :: v, w, w', h1, h2, h => by
    have s1 := spec_le u
    have s2 := spec_le v
    rcases h with ⟨a, b, rfl, rfl, hab⟩ | h
    · exact Or.inl hab
    · cases x with
      | some a =>
        simp only [List.length_cons, spec] at h1
        cases y with
        | some b =>
          simp only [List.length_cons, spec] at h2
          exact Or.inr (fill_apart (by omega) (by omega) h)
        | none =>
          simp only [List.length_cons, spec] at h2
          cases w' with
          | nil => simp only [List.length_nil] at h2; omega
          | cons q w' =>
            simp only [List.length_cons] at h2
            exact Or.inr (fill_apart (by omega) (by omega) h)
      | none =>
        simp only [List.length_cons, spec] at h1
        cases w with
        | nil => simp only [List.length_nil] at h1; omega
        | cons p w =>
          simp only [List.length_cons] at h1
          cases y with
          | some b =>
            simp only [List.length_cons, spec] at h2
            exact Or.inr (fill_apart (by omega) (by omega) h)
          | none =>
            simp only [List.length_cons, spec] at h2
            cases w' with
            | nil => simp only [List.length_nil] at h2; omega
            | cons q w' =>
              simp only [List.length_cons] at h2
              exact Or.inr (fill_apart (by omega) (by omega) h)
  | [], _, _, _, _, _, h => by simp [PApart] at h
  | _ :: _, [], _, _, _, _, h => by simp [PApart] at h

theorem not_papart_of_spec : ∀ {u v : List (Option ℕ)}, spec u = 0 → ¬ PApart u v
  | [], _, _, h => by simp [PApart] at h
  | none :: u, y :: v, hs, h => by
    rcases h with ⟨a, b, h1, _⟩ | h
    · simp at h1
    · exact not_papart_of_spec (u := u) (by simpa [spec] using hs) h
  | some _ :: _, _, hs, _ => by simp [spec] at hs
  | none :: _, [], _, h => by simp [PApart] at h

/-- In a code of weight above 1 every word fixes a block. -/
theorem spec_pos {z : ℝ} {C : List (List (Option ℕ))} (hC : C.Pairwise PApart) (hw : 1 < wt z C) :
    ∀ u ∈ C, 0 < spec u := by
  intro u hu
  rcases Nat.eq_zero_or_pos (spec u) with h0 | h
  swap
  · exact h
  exfalso
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hu
  rw [List.pairwise_append] at hC
  have hr : r = [] := by
    rcases r with _ | ⟨v, r⟩
    · rfl
    · exact absurd ((List.pairwise_cons.mp hC.2.1).1 v (by simp)) (not_papart_of_spec h0)
  have hl : l = [] := by
    rcases l with _ | ⟨v, l⟩
    · rfl
    · exact absurd (hC.2.2 v (by simp) u (by simp)).symm (not_papart_of_spec h0)
  subst hr hl
  simp [wt, h0] at hw

theorem wt_attach (z : ℝ) (C : List (List (Option ℕ))) : wt z C = (C.attach.map fun u => z ^ spec u.1).sum := by
  unfold wt
  rw [← List.attach_map_subtype_val C, List.map_map]
  simp [Function.comp_def]

theorem LL.pad (r : ℕ) : LL r 1 :=
  ⟨[List.replicate r (POOL.headD 0)], rfl, fun u hu => by
    rw [List.mem_singleton] at hu
    subst hu
    exact ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide +kernel⟩, by simp⟩

/-- Lists of words as a finite set of functions. -/
theorem LL.finset {k m : ℕ} (h : LL k m) : ∃ S : Finset (Fin k → Ltr), LIndep k S ∧ S.card = m := by
  classical
  obtain ⟨S, h1, h2, h3⟩ := h
  let g : {u // u ∈ S} → Fin k → Ltr := fun u i =>
    ⟨u.1[i.1]'(by rw [(h2 u.1 u.2).1]; exact i.2), (h2 u.1 u.2).2 _ (List.getElem_mem _)⟩
  have hfar : ∀ u v : {u // u ∈ S}, Apart u.1 v.1 → Far (fun i => (g u i).1) fun i => (g v i).1 := by
    intro u v huv
    obtain ⟨i, h, h', hi⟩ := huv.far
    exact ⟨⟨i, by rw [← (h2 u.1 u.2).1]; exact h⟩, hi⟩
  have hp : (S.attach.map g).Pairwise fun u v => Far (fun i => (u i).1) fun i => (v i).1 := by
    rw [List.pairwise_map]
    have : S.attach.Pairwise fun u v => Apart u.1 v.1 := by
      rw [← List.pairwise_map (f := Subtype.val) (R := Apart), List.attach_map_subtype_val]
      exact h3
    exact this.imp fun h => hfar _ _ h
  have hirr : ∀ u : Fin k → Ltr, ¬ Far (fun i => (u i).1) fun i => (u i).1 := by
    rintro u ⟨i, hi⟩
    rw [clash_refl] at hi
    exact absurd hi (by simp)
  have hnd : (S.attach.map g).Nodup := hp.imp fun {u v} h e => by subst e; exact hirr _ h
  refine ⟨(S.attach.map g).toFinset, ?_, ?_⟩
  · intro u hu v hv hne
    have : Std.Symm fun u v : Fin k → Ltr => Far (fun i => (u i).1) fun i => (v i).1 :=
      ⟨fun _ _ ⟨i, hi⟩ => ⟨i, by rw [clash_symm]; exact hi⟩⟩
    exact hp.forall (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hne
  · rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_attach, h1]

/-- A code of weight above 1 gives pool words of every length `k`, at least `T^k / T^e` of them. -/
theorem LL_of_code {T : ℝ} (hT : 1 ≤ T) {e : ℕ} {C : List (List (Option ℕ))} (hw : 1 < wt T⁻¹ C)
    (hC : ∀ u ∈ C, u.length = e ∧ ∀ x, some x ∈ u → x ∈ POOL) (hp : C.Pairwise PApart) :
    ∀ k, ∃ m, LL k m ∧ T ^ k ≤ T ^ e * (m : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hpos := spec_pos hp hw
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < e
    · exact ⟨1, LL.pad k, by simpa using pow_le_pow_right₀ hT hk.le⟩
    push Not at hk
    have hs : ∀ u ∈ C, spec u ≤ k := fun u hu => (spec_le u).trans ((hC u hu).1.le.trans hk)
    have hst : ∀ u : {u // u ∈ C}, ∃ S : List (List ℕ),
        (∀ w ∈ S, w.length = k - spec u.1 ∧ ∀ x ∈ w, x ∈ POOL) ∧ S.Pairwise Apart ∧
        T ^ (k - spec u.1) ≤ T ^ e * (S.length : ℝ) := by
      intro u
      obtain ⟨m, ⟨S, h1, h2, h3⟩, h4⟩ := ih (k - spec u.1) (by have := hpos u.1 u.2; have := hs u.1 u.2; omega)
      exact ⟨S, h2, h3, by rw [h1]; exact h4⟩
    choose S hS1 hS2 hS3 using hst
    have hlen : ∀ u : {u // u ∈ C}, ∀ w ∈ S u, u.1.length ≤ w.length + spec u.1 := by
      intro u w hw
      have := (hS1 u w hw).1; have := (hC u.1 u.2).1; have := hs u.1 u.2
      omega
    refine ⟨_, ⟨C.attach.flatMap fun u => (S u).map (fill u.1), rfl, ?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨u, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      refine ⟨?_, fill_mem _ _ (hC u.1 u.2).2 (hS1 u w hw).2⟩
      rw [fill_length _ _ (hlen u w hw), (hS1 u w hw).1]
      have := hs u.1 u.2
      omega
    · rw [List.pairwise_flatMap]
      constructor
      · intro u _
        rw [List.pairwise_map]
        refine (hS2 u).imp_of_mem fun {w w'} h h' hww => ?_
        exact fill_apart_same _ (hlen u w h) ((hS1 u w h).1.trans (hS1 u w' h').1.symm) hww
      · have hp' : C.attach.Pairwise fun u v => PApart u.1 v.1 := by
          rw [← List.pairwise_map (f := Subtype.val) (R := PApart), List.attach_map_subtype_val]
          exact hp
        refine hp'.imp fun {u v} huv x hx y hy => ?_
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hy
        exact fill_apart (hlen u w hw) (hlen v w' hw') huv
    · rw [List.length_flatMap, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
      have h1 : T ^ k ≤ (C.attach.map fun u => T ^ (k - spec u.1)).sum := by
        have h2 : (C.attach.map fun u => T ^ (k - spec u.1)).sum = T ^ k * wt T⁻¹ C := by
          rw [wt_attach, ← List.sum_map_mul_left]
          congr 1
          refine List.map_congr_left fun u _ => ?_
          rw [inv_pow, pow_sub₀ _ hT0.ne' (hs u.1 u.2)]
        rw [h2]
        exact le_mul_of_one_le_right (pow_nonneg hT0.le _) hw.le
      refine h1.trans (List.sum_le_sum fun u _ => ?_)
      simpa using hS3 u

theorem seq {T : ℝ} (hT : 1 ≤ T) {e : ℕ} {C : List (List (Option ℕ))} (hw : 1 < wt T⁻¹ C)
    (hC : ∀ u ∈ C, u.length = e ∧ ∀ x, some x ∈ u → x ∈ POOL) (hp : C.Pairwise PApart) (k : ℕ) :
    ∃ S : Finset (Fin k → Ltr), LIndep k S ∧ T ^ k ≤ T ^ e * (S.card : ℝ) := by
  obtain ⟨m, h, hm⟩ := LL_of_code hT hw hC hp k
  obtain ⟨S, hS, hc⟩ := h.finset
  exact ⟨S, hS, by rw [hc]; exact hm⟩

/-! ### The 17 outside blocks -/

/-- One of the 17 blocks. -/
def outVal (b : Fin 17) : ℕ := OUT.getD b.val 0

theorem out_facts : (∀ b : Fin 17, outVal b ∉ POOL ∧ ∀ x ∈ POOL, clash (outVal b) x = false) ∧
    ∀ b b' : Fin 17, b ≠ b' → clash (outVal b) (outVal b') = false := by
  decide +kernel

theorem outVal_inj {b b' : Fin 17} (h : outVal b = outVal b') : b = b' := by
  by_contra hne
  have := out_facts.2 b b' hne
  rw [h, clash_refl] at this
  exact absurd this (by simp)

section mix
variable {N : ℕ}

/-- A pool word on the places of `K`, an outside block on every other place. -/
noncomputable def mixMk (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 17) : Fin N → ℕ :=
  fun i => if h : i ∈ K then (s (K.equivFin ⟨i, h⟩)).1 else outVal (c ⟨i, h⟩)

theorem mixMk_mem_pool (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 17) (i : Fin N) :
    mixMk K s c i ∈ POOL ↔ i ∈ K := by
  unfold mixMk
  by_cases h : i ∈ K
  · simp only [h, dite_true, iff_true]; exact (s _).2
  · simp only [h, dite_false, iff_false]; exact (out_facts.1 _).1

theorem mixMk_at (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 17) (r : Fin K.card) :
    mixMk K s c (K.equivFin.symm r).1 = (s r).1 := by
  unfold mixMk
  have h : (K.equivFin.symm r).1 ∈ K := (K.equivFin.symm r).2
  simp only [h, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

theorem mixMk_off (K : Finset (Fin N)) (s : Fin K.card → Ltr) (c : {i // i ∉ K} → Fin 17) (j : {i // i ∉ K}) :
    mixMk K s c j.1 = outVal (c j) := by
  unfold mixMk
  simp only [j.2, dite_false, Subtype.coe_eta]

theorem mixMk_sep_same {K : Finset (Fin N)} {s₁ s₂ : Fin K.card → Ltr} {c₁ c₂ : {i // i ∉ K} → Fin 17}
    (hind : s₁ ≠ s₂ → Far (fun r => (s₁ r).1) fun r => (s₂ r).1) (hne : mixMk K s₁ c₁ ≠ mixMk K s₂ c₂) :
    Far (mixMk K s₁ c₁) (mixMk K s₂ c₂) := by
  by_cases hss : s₁ = s₂
  · subst hss
    by_cases hcc : c₁ = c₂
    · exact absurd (by rw [hcc]) hne
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hcc
      refine ⟨j.1, ?_⟩
      rw [mixMk_off, mixMk_off]
      exact out_facts.2 _ _ hj
  · obtain ⟨r, hr⟩ := hind hss
    refine ⟨(K.equivFin.symm r).1, ?_⟩
    rw [mixMk_at, mixMk_at]
    exact hr

theorem mixMk_sep_diff {K₁ K₂ : Finset (Fin N)} (s₁ : Fin K₁.card → Ltr) (s₂ : Fin K₂.card → Ltr)
    (c₁ : {i // i ∉ K₁} → Fin 17) (c₂ : {i // i ∉ K₂} → Fin 17) (hK : K₁ ≠ K₂) :
    Far (mixMk K₁ s₁ c₁) (mixMk K₂ s₂ c₂) := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ K₁ ↔ i ∈ K₂) := by
    by_contra h
    push Not at h
    exact hK (Finset.ext h)
  refine ⟨i, ?_⟩
  by_cases h1 : i ∈ K₁
  · have h2 : i ∉ K₂ := fun h2 => hi ⟨fun _ => h2, fun _ => h1⟩
    have hv : mixMk K₂ s₂ c₂ i = outVal (c₂ ⟨i, h2⟩) := mixMk_off K₂ s₂ c₂ ⟨i, h2⟩
    rw [hv, clash_symm]
    exact (out_facts.1 _).2 _ ((mixMk_mem_pool K₁ s₁ c₁ i).mpr h1)
  · have h2 : i ∈ K₂ := by
      by_contra h2
      exact hi ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hv : mixMk K₁ s₁ c₁ i = outVal (c₁ ⟨i, h1⟩) := mixMk_off K₁ s₁ c₁ ⟨i, h1⟩
    rw [hv]
    exact (out_facts.1 _).2 _ ((mixMk_mem_pool K₂ s₂ c₂ i).mpr h2)

theorem mixMk_inj (K : Finset (Fin N)) :
    Function.Injective fun p : (Fin K.card → Ltr) × ({i // i ∉ K} → Fin 17) => mixMk K p.1 p.2 := by
  rintro ⟨s, c⟩ ⟨s', c'⟩ h
  simp only at h
  have hs : s = s' := by
    funext r
    have := congrFun h (K.equivFin.symm r).1
    rw [mixMk_at, mixMk_at] at this
    exact Subtype.ext this
  have hc : c = c' := by
    funext j
    have := congrFun h j.1
    rw [mixMk_off, mixMk_off] at this
    exact outVal_inj this
  rw [hs, hc]

/-- All mixed words with pool part on `K`, the pool words of length `k` taken from `SS k`. -/
noncomputable def mixPiece (SS : (k : ℕ) → Finset (Fin k → Ltr)) (K : Finset (Fin N)) : Finset (Fin N → ℕ) :=
  (SS K.card ×ˢ (Finset.univ : Finset ({i // i ∉ K} → Fin 17))).image fun p => mixMk K p.1 p.2

noncomputable def mixBig (SS : (k : ℕ) → Finset (Fin k → Ltr)) : Finset (Fin N → ℕ) :=
  (Finset.univ : Finset (Finset (Fin N))).biUnion (mixPiece SS)

theorem mixBig_sep (SS : (k : ℕ) → Finset (Fin k → Ltr)) (hSS : ∀ k, LIndep k (SS k)) :
    ∀ u ∈ mixBig (N := N) SS, ∀ v ∈ mixBig SS, u ≠ v → Far u v := by
  intro u hu v hv hne
  obtain ⟨K₁, _, hu⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨K₂, _, hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨⟨s₁, c₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨⟨s₂, c₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hv
  by_cases hK : K₁ = K₂
  · subst hK
    exact mixMk_sep_same (hSS _ s₁ (Finset.mem_product.mp hp₁).1 s₂ (Finset.mem_product.mp hp₂).1) hne
  · exact mixMk_sep_diff s₁ s₂ c₁ c₂ hK

theorem card_compl_sub (K : Finset (Fin N)) : Fintype.card {i // i ∉ K} = N - K.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

theorem mixBig_card (SS : (k : ℕ) → Finset (Fin k → Ltr)) :
    (mixBig (N := N) SS).card = ∑ K : Finset (Fin N), (SS K.card).card * 17 ^ (N - K.card) := by
  unfold mixBig
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun K _ => ?_
    unfold mixPiece
    rw [Finset.card_image_of_injective _ (mixMk_inj K), Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, card_compl_sub]
  · intro K₁ _ K₂ _ hK
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨⟨s₁, c₁⟩, _, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨⟨s₂, c₂⟩, _, he⟩ := Finset.mem_image.mp hw₂
    apply hK
    ext i
    rw [← mixMk_mem_pool K₁ s₁ c₁ i, ← mixMk_mem_pool K₂ s₂ c₂ i, he]

/-! ### Blocks as letters -/

/-- Letter `i` of a block. -/
def dig (x : ℕ) (i : Fin 3) : Fin 11 := ⟨x / 11 ^ i.val % 11, Nat.mod_lt _ (by norm_num)⟩

theorem near_iff (x y : ℕ) : near x y = true ↔
    adjC11 ⟨x % 11, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 11, Nat.mod_lt _ (by norm_num)⟩ := by
  simp only [near, adjC11, Bool.or_eq_true, beq_iff_eq, Fin.mk.injEq]
  omega

theorem clash_of_dig {x y : ℕ} (h : ∀ i, adjC11 (dig x i) (dig y i)) : clash x y = true := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [dig, Fin.val_zero, pow_zero, Nat.div_one] at h0
  simp only [dig, Fin.val_one, pow_one] at h1
  simp only [dig, Fin.val_two] at h2
  norm_num at h2
  unfold clash
  rw [(near_iff _ _).mpr h0, (near_iff _ _).mpr h1, (near_iff _ _).mpr h2]
  rfl

/-- Spell each block out as its three letters. -/
def mixEnc (w : Fin N → ℕ) : Fin (N * 3) → Fin 11 := fun k => dig (w (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

theorem enc_far {u v : Fin N → ℕ} (h : Far u v) : ∃ k, ¬ adjC11 (mixEnc u k) (mixEnc v k) := by
  obtain ⟨g, hg⟩ := h
  have : ∃ i : Fin 3, ¬ adjC11 (dig (u g) i) (dig (v g) i) := by
    by_contra hall
    push Not at hall
    rw [clash_of_dig hall] at hg
    exact absurd hg (by simp)
  obtain ⟨i, hi⟩ := this
  refine ⟨finProdFinEquiv (g, i), ?_⟩
  simpa [mixEnc] using hi

theorem mixBig_letters (SS : (k : ℕ) → Finset (Fin k → Ltr)) (hSS : ∀ k, LIndep k (SS k)) :
    IsIndepSet (N * 3) ((mixBig (N := N) SS).image mixEnc) ∧
      ((mixBig (N := N) SS).image mixEnc).card = (mixBig (N := N) SS).card := by
  have hsep := mixBig_sep (N := N) SS hSS
  constructor
  · intro x hx y hy hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, hk⟩ := enc_far (hsep u hu v hv fun e => hadj.1 (by rw [e]))
    exact hk (hadj.2 k)
  · refine Finset.card_image_of_injOn fun u hu v hv he => ?_
    by_contra huv
    obtain ⟨k, hk⟩ := enc_far (hsep u hu v hv huv)
    exact hk (by rw [show mixEnc u = mixEnc v from he]; exact adjC11_refl _)

end mix

/-! ### The bound -/

theorem capacity_gt {T : ℝ} (hT : 1 ≤ T) {e : ℕ} {C : List (List (Option ℕ))} (hw : 1 < wt T⁻¹ C)
    (hC : ∀ u ∈ C, u.length = e ∧ ∀ x, some x ∈ u → x ∈ POOL) (hp : C.Pairwise PApart) {R : ℝ} (hR : 0 < R)
    (hR3 : R ^ 3 < T + 17) : R < shannonCapacityC11 := by
  choose SS hSS hb using seq hT hw hC hp
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hTn : 0 < T ^ e := pow_pos hT0 _
  have hR30 : 0 < R ^ 3 := pow_pos hR 3
  set a : ℝ := (T + 17) / R ^ 3
  have ha : 1 < a := (one_lt_div hR30).mpr hR3
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T ^ e) ha
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, pow_zero] at hN
      exact absurd hN (not_lt.mpr (one_le_pow₀ hT))
    · exact h
  obtain ⟨hind, hcard⟩ := mixBig_letters (N := N) SS hSS
  have hsum : (T + 17) ^ N ≤ T ^ e * ((mixBig (N := N) SS).card : ℝ) := by
    rw [mixBig_card, Nat.cast_sum, Finset.mul_sum]
    have key := Finset.sum_pow_mul_eq_add_pow T 17 (Finset.univ : Finset (Fin N))
    rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at key
    rw [← key]
    refine Finset.sum_le_sum fun K _ => ?_
    push_cast
    have h2 : (0 : ℝ) ≤ 17 ^ (N - K.card) := by positivity
    calc T ^ K.card * 17 ^ (N - K.card) ≤ (T ^ e * ((SS K.card).card : ℝ)) * 17 ^ (N - K.card) :=
          mul_le_mul_of_nonneg_right (hb K.card) h2
      _ = T ^ e * (((SS K.card).card : ℝ) * 17 ^ (N - K.card)) := by ring
  have hlt : R ^ (N * 3) < (((mixBig (N := N) SS).image mixEnc).card : ℝ) := by
    rw [hcard]
    have e1 : (T + 17) ^ N = a ^ N * (R ^ 3) ^ N := by
      rw [← mul_pow, show a * R ^ 3 = T + 17 from div_mul_cancel₀ _ hR30.ne']
    have h3 : T ^ e * (R ^ 3) ^ N < a ^ N * (R ^ 3) ^ N := mul_lt_mul_of_pos_right hN (pow_pos hR30 N)
    rw [← e1] at h3
    have h5 := lt_of_mul_lt_mul_left (lt_of_lt_of_le h3 hsum) hTn.le
    rwa [← pow_mul, mul_comm 3 N] at h5
  have hmax : R ^ (N * 3) < (maxIndepSet (N * 3) : ℝ) := lt_of_lt_of_le hlt (by exact_mod_cast card_le_maxIndepSet hind)
  have hd : 0 < N * 3 := Nat.mul_pos hNpos (by norm_num)
  have hd' : (0 : ℝ) < ((N * 3 : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hroot := Real.rpow_lt_rpow (pow_nonneg hR.le (N * 3)) hmax (inv_pos.mpr hd')
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, mul_inv_cancel₀ hd'.ne', Real.rpow_one] at hroot
  exact lt_of_lt_of_le hroot (le_ciSup capacity_bddAbove ⟨N * 3, hd⟩)

/-- **The Shannon capacity of the 11-cycle is above 5.29559104573602954308.** -/
theorem c11_bound : (529559104573602954308 / 10 ^ 20 : ℝ) < shannonCapacityC11 := by
  have hD : (0 : ℝ) < tDen := by norm_num [tDen]
  have hT : (1 : ℝ) ≤ (tNum : ℝ) / tDen := (one_le_div hD).mpr (by exact_mod_cast t_ge)
  obtain ⟨C, hw, hC, hp⟩ := final
  have hi : ((tNum : ℝ) / tDen)⁻¹ = (tDen : ℝ) / tNum := inv_div _ _
  refine capacity_gt hT (by rw [hi]; exact hw) hC hp (by norm_num) ?_
  have h : (rNum : ℝ) ^ 3 * tDen < (tNum + 17 * tDen) * (rDen : ℝ) ^ 3 := by exact_mod_cast r_lt
  have hr : (529559104573602954308 / 10 ^ 20 : ℝ) = (rNum : ℝ) / rDen := by norm_num [rNum, rDen]
  have hrD : (0 : ℝ) < (rDen : ℝ) ^ 3 := by norm_num [rDen]
  rw [hr, div_pow, div_lt_iff₀ hrD]
  have e : ((tNum : ℝ) / tDen + 17) * (rDen : ℝ) ^ 3 = (tNum + 17 * tDen) * (rDen : ℝ) ^ 3 / tDen := by
    field_simp
  rw [e, lt_div_iff₀ hD]
  exact h

end C11

#print axioms C11.c11_bound
