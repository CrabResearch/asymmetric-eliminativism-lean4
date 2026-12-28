import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Disagreement and consciousness

The binary votes in §§3.1–3.2 are indexed by a finite set of methods. Count
rules need only agree on realizable counts. In §4 we compare functions on the
report space itself, so equality of losses holds even before integration.
-/

namespace Proofs.Consciousness.CS_A1

open MeasureTheory

/-! ## §3.1. Equal treatment of methods -/

section Votes

variable {n : ℕ}

def yesCount (v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => v i = true).card

def Anonymous (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → Bool), f (v ∘ σ) = f v

theorem yesCount_le (v : Fin n → Bool) : yesCount v ≤ n := by
  simpa [yesCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => v i = true)

theorem yesCount_perm (σ : Equiv.Perm (Fin n)) (v : Fin n → Bool) :
    yesCount (v ∘ σ) = yesCount v := by
  unfold yesCount
  apply Finset.card_equiv σ
  intro i
  simp

/-- Match yes voters and no voters separately, then put the two bijections together. -/
theorem perm_of_yesCount_eq {v w : Fin n → Bool} (h : yesCount v = yesCount w) :
    ∃ σ : Equiv.Perm (Fin n), v ∘ σ = w := by
  have hc : Fintype.card {i // w i = true} = Fintype.card {i // v i = true} := by
    simpa only [Fintype.card_subtype, yesCount] using h.symm
  let e := Fintype.equivOfCardEq hc
  let e' : {i // ¬ w i = true} ≃ {i // ¬ v i = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc])
  let σ := (Equiv.sumCompl (fun i => w i = true)).symm.trans
    ((Equiv.sumCongr e e').trans (Equiv.sumCompl (fun i => v i = true)))
  refine ⟨σ, ?_⟩
  funext i
  obtain ⟨x, rfl⟩ := (Equiv.sumCompl (fun i => w i = true)).surjective i
  simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases x with
  | inl a => exact (e a).property.trans a.property.symm
  | inr a =>
    exact (Bool.eq_false_iff.mpr (e' a).property).trans
      (Bool.eq_false_iff.mpr a.property).symm

/-- A nested family of representatives, also used to transport monotonicity. -/
def firstYes (n k : ℕ) (i : Fin n) : Bool := decide (i.val < k)

theorem yesCount_firstYes {k : ℕ} (hk : k ≤ n) : yesCount (firstYes n k) = k := by
  unfold yesCount
  conv_rhs => rw [← Fintype.card_fin k, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun i _ => i.castLE hk) ?_ ?_ ?_
  · intro i _
    simp [firstYes, i.isLt]
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun x : Fin n => x.val) he)
  · intro i hi
    have hi' : i.val < k := by simpa [firstYes] using hi
    exact ⟨⟨i.val, hi'⟩, Finset.mem_univ _, rfl⟩

theorem anonymous_iff_count (f : (Fin n → Bool) → Bool) :
    Anonymous f ↔ ∃ R : ℕ → Bool, ∀ v, f v = R (yesCount v) := by
  constructor
  · intro ha
    refine ⟨fun k => f (firstYes n k), fun v => ?_⟩
    obtain ⟨σ, hv⟩ := perm_of_yesCount_eq (yesCount_firstYes (yesCount_le v))
    exact (congrArg f hv.symm).trans (ha σ (firstYes n (yesCount v)))
  · rintro ⟨R, hR⟩ σ v
    rw [hR, hR, yesCount_perm]

def MonoCount (n : ℕ) (R : ℕ → Bool) : Prop :=
  ∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n → R k₁ = true → R k₂ = true

def Unanimous (n : ℕ) (R : ℕ → Bool) : Prop :=
  R 0 = false ∧ R n = true

def Reverses (n : ℕ) (R : ℕ → Bool) : Prop :=
  ∀ k ≤ n, R (n - k) = !R k

def byCount (R : ℕ → Bool) (v : Fin n → Bool) : Bool := R (yesCount v)

/-- One can change any subset of no votes to yes votes. -/
def MonotoneList (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ v w, (∀ i, v i = true → w i = true) → f v = true → f w = true

def UnanimousList (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ => false) = false ∧ f (fun _ => true) = true

def NeutralList (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ v, f (fun i => !(v i)) = !(f v)

theorem byCount_anonymous (R : ℕ → Bool) : Anonymous (byCount (n := n) R) :=
  (anonymous_iff_count _).mpr ⟨R, fun _ => rfl⟩

theorem byCount_mono_iff (R : ℕ → Bool) :
    MonotoneList (byCount (n := n) R) ↔ MonoCount n R := by
  constructor
  · intro hf j k hjk hk
    have hv : ∀ i, firstYes n j i = true → firstYes n k i = true := by
      intro i hi
      simp only [firstYes, decide_eq_true_eq] at hi ⊢
      exact lt_of_lt_of_le hi hjk
    simpa only [byCount, yesCount_firstYes (hjk.trans hk), yesCount_firstYes hk] using
      hf _ _ hv
  · intro hR v w hv
    apply hR _ _ _ (yesCount_le w)
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv i (Finset.mem_filter.mp hi).2⟩

theorem byCount_unanimous_iff (R : ℕ → Bool) :
    UnanimousList (byCount (n := n) R) ↔ Unanimous n R := by
  simp [UnanimousList, byCount, yesCount, Unanimous]

theorem yesCount_flip (v : Fin n → Bool) :
    yesCount (fun i => !(v i)) = n - yesCount v := by
  have h : yesCount v + yesCount (fun i => !(v i)) = n := by
    simpa [yesCount] using Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i => v i = true)
  omega

theorem byCount_neutral_iff (R : ℕ → Bool) :
    NeutralList (byCount (n := n) R) ↔ Reverses n R := by
  constructor
  · intro hf k hk
    simpa only [byCount, yesCount_flip, yesCount_firstYes hk] using hf (firstYes n k)
  · intro hR v
    simpa only [byCount, yesCount_flip] using hR _ (yesCount_le v)

def anyYes (k : ℕ) : Bool := decide (0 < k)

def allYes (n k : ℕ) : Bool := decide (k = n)

theorem anyYes_rules (hn : 0 < n) : MonoCount n anyYes ∧ Unanimous n anyYes := by
  refine ⟨?_, by simp [Unanimous, anyYes, hn]⟩
  intro j k hjk _ hj
  simp only [anyYes, decide_eq_true_eq] at hj ⊢
  exact lt_of_lt_of_le hj hjk

theorem allYes_rules (hn : 0 < n) : MonoCount n (allYes n) ∧ Unanimous n (allYes n) := by
  refine ⟨?_, by simp [Unanimous, allYes, hn.ne]⟩
  intro j k hjk hk hj
  simp only [allYes, decide_eq_true_eq] at hj ⊢
  omega

/-- P1. The two extremal rules give opposite answers at every interior count. -/
theorem mixed_count {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∃ R₁ R₂ : ℕ → Bool, (MonoCount n R₁ ∧ Unanimous n R₁) ∧
      (MonoCount n R₂ ∧ Unanimous n R₂) ∧ R₁ k ≠ R₂ k := by
  have hn := hk.trans hkn
  exact ⟨anyYes, allYes n, anyYes_rules hn, allYes_rules hn,
    by simp [anyYes, allYes, hk, hkn.ne]⟩

theorem byCount_rules {R : ℕ → Bool} (h : MonoCount n R ∧ Unanimous n R) :
    Anonymous (byCount (n := n) R) ∧ MonotoneList (byCount (n := n) R) ∧
      UnanimousList (byCount (n := n) R) :=
  ⟨byCount_anonymous R, (byCount_mono_iff R).mpr h.1, (byCount_unanimous_iff R).mpr h.2⟩

/-- The very same pair of rules works on every mixed profile, in any ordering. -/
theorem mixed_list (v : Fin n → Bool) (hk : 0 < yesCount v) (hkn : yesCount v < n) :
    ∃ f g : (Fin n → Bool) → Bool,
      (Anonymous f ∧ MonotoneList f ∧ UnanimousList f) ∧
      (Anonymous g ∧ MonotoneList g ∧ UnanimousList g) ∧
      f v = true ∧ g v = false := by
  have hn := hk.trans hkn
  exact ⟨byCount anyYes, byCount (allYes n), byCount_rules (anyYes_rules hn),
    byCount_rules (allYes_rules hn), by simp [byCount, anyYes, hk],
    by simp [byCount, allYes, hkn.ne]⟩

/-! ## §3.2. Equal treatment of actions -/

def NonneutralExample (f : (Fin n → Bool) → Bool) : Prop :=
  Anonymous f ∧ MonotoneList f ∧ UnanimousList f ∧ ¬ NeutralList f

theorem neutrality_separation (hn : 2 ≤ n) :
    NonneutralExample (byCount (n := n) anyYes) ∧
    NonneutralExample (byCount (n := n) (allYes n)) := by
  have hp : 0 < n := by omega
  obtain ⟨a, b, c⟩ := byCount_rules (anyYes_rules hp)
  obtain ⟨d, e, f⟩ := byCount_rules (allYes_rules hp)
  refine ⟨⟨a, b, c, ?_⟩, ⟨d, e, f, ?_⟩⟩
  · intro h
    have hr := (byCount_neutral_iff anyYes).mp h 1 (by omega)
    simp [anyYes, show 0 < n - 1 by omega] at hr
  · intro h
    have hr := (byCount_neutral_iff (allYes n)).mp h 1 (by omega)
    simp [allYes, show n - 1 ≠ n by omega, show 1 ≠ n by omega] at hr

/-- P2. The threshold is forced only on the domain of realizable counts. -/
theorem odd_count (m : ℕ) (R : ℕ → Bool) :
    MonoCount (2 * m + 1) R ∧ Reverses (2 * m + 1) R ↔
      ∀ k ≤ 2 * m + 1, R k = decide (m < k) := by
  constructor
  · rintro ⟨hm, hr⟩
    have low (k : ℕ) (hk : k ≤ m) : R k = false := by
      by_contra h
      have hy : R k = true := by simpa using h
      have hcomp := hm k (2 * m + 1 - k) (by omega) (by omega) hy
      rw [hr k (by omega), hy] at hcomp
      contradiction
    intro k hk
    by_cases h : m < k
    · have hc := hr k hk
      rw [low _ (by omega)] at hc
      cases he : R k <;> simp [he, h] at hc ⊢
    · simp [h, low k (by omega)]
  · intro h
    constructor
    · intro j k hjk hk
      rw [h j (hjk.trans hk), h k hk, decide_eq_true_eq, decide_eq_true_eq]
      exact fun hj => lt_of_lt_of_le hj hjk
    · intro k hk
      rw [h _ (by omega), h k hk]
      by_cases hl : m < k
      · simp [hl, show ¬ m < 2 * m + 1 - k by omega]
      · simp [hl, show m < 2 * m + 1 - k by omega]

/-- P3. The middle count is a fixed point of complementation, even at n = 0. -/
theorem tied_count (m : ℕ) : ¬ ∃ R : ℕ → Bool, Reverses (2 * m) R := by
  rintro ⟨R, hr⟩
  have h := hr m (by omega)
  rw [show 2 * m - m = m by omega] at h
  cases he : R m <;> simp [he] at h

def majority (v : Fin n → Bool) : Bool := decide (n / 2 < yesCount v)

/-- May's binary characterization, with a decisive output and no abstentions. -/
theorem may_odd (m : ℕ) (f : (Fin (2 * m + 1) → Bool) → Bool) :
    Anonymous f ∧ MonotoneList f ∧ NeutralList f ↔ f = majority := by
  have half : (2 * m + 1) / 2 = m := by omega
  constructor
  · rintro ⟨ha, hm, hr⟩
    obtain ⟨R, hR⟩ := (anonymous_iff_count f).mp ha
    have he : f = byCount R := funext hR
    rw [he] at hm hr
    have h := (odd_count m R).mp
      ⟨(byCount_mono_iff R).mp hm, (byCount_neutral_iff R).mp hr⟩
    funext v
    rw [hR, h _ (yesCount_le v), majority, half]
  · intro hf
    let R := fun k => decide (m < k)
    have he : f = byCount R := by
      funext v
      rw [hf, majority, half]
      rfl
    rw [he]
    obtain ⟨hm, hr⟩ := (odd_count m R).mpr (fun _ _ => rfl)
    exact ⟨byCount_anonymous R, (byCount_mono_iff R).mpr hm, (byCount_neutral_iff R).mpr hr⟩

theorem may_unique (m : ℕ) :
    ∃! f : (Fin (2 * m + 1) → Bool) → Bool, Anonymous f ∧ MonotoneList f ∧ NeutralList f :=
  ⟨majority, (may_odd m _).mpr rfl, fun f => (may_odd m f).mp⟩

/-- At even size the contradiction already follows without monotonicity. -/
theorem anonymous_neutral_even (m : ℕ) :
    ¬ ∃ f : (Fin (2 * m) → Bool) → Bool, Anonymous f ∧ NeutralList f := by
  rintro ⟨f, ha, hr⟩
  obtain ⟨R, hR⟩ := (anonymous_iff_count f).mp ha
  have he : f = byCount R := funext hR
  rw [he] at hr
  exact tied_count m ⟨R, (byCount_neutral_iff R).mp hr⟩

theorem may_even (m : ℕ) :
    ¬ ∃ f : (Fin (2 * m) → Bool) → Bool, Anonymous f ∧ MonotoneList f ∧ NeutralList f := by
  rintro ⟨f, ha, _, hr⟩
  exact anonymous_neutral_even m ⟨f, ha, hr⟩

/-- The opening yes, yes, no example survives every reordering. -/
theorem three_votes (σ : Equiv.Perm (Fin 3)) :
    majority (firstYes 3 2 ∘ σ) = true := by
  rw [majority, yesCount_perm, yesCount_firstYes (by decide : 2 ≤ 3)]
  decide

end Votes

/-! ## §4. Restrictions to the graph of the verdict -/

universe uX uC uA uY uZ uD

section Information

variable {X : Type uX} {C : Type uC} {A : Type uA} {Y : Type uY} {D : Type uD}

def induced (f : X → C) (d : X → C → A) (x : X) : A := d x (f x)

/-- P4, with the two directions stated pointwise as in the appendix. -/
theorem same_actions_pointwise (f : X → C) :
    (∀ d : X → C → A, ∃ g : X → A, ∀ x, d x (f x) = g x) ∧
    (∀ g : X → A, ∃ d : X → C → A, ∀ x, d x (f x) = g x) :=
  ⟨fun d => ⟨induced f d, fun _ => rfl⟩, fun g => ⟨fun x _ => g x, fun _ => rfl⟩⟩

theorem same_actions (f : X → C) :
    {g : X → A | ∃ d : X → C → A, ∀ x, d x (f x) = g x} = Set.univ :=
  Set.eq_univ_of_forall (same_actions_pointwise f).2

theorem induced_range (f : X → C) :
    Set.range (induced (A := A) f) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  exact ⟨fun x _ => g x, rfl⟩

/-- The bijection is on induced functions. Raw policies can differ off the graph. -/
def actionEquiv (f : X → C) : Set.range (induced (A := A) f) ≃ (X → A) where
  toFun g := g.val
  invFun g := ⟨g, fun x _ => g x, rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem induced_bijective (f : X → C) :
    Function.Bijective (fun g : Set.range (induced (A := A) f) => g.val) :=
  (actionEquiv (A := A) f).bijective

def pointwiseLoss (L : A → Y → ℝ) (g : X → A) (p : X × Y) : ℝ := L (g p.1) p.2

theorem same_pointwise_losses (f : X → C) (L : A → Y → ℝ) :
    Set.range (fun d : X → C → A => pointwiseLoss L (induced f d)) =
      Set.range (fun g : X → A => pointwiseLoss L g) := by
  ext ℓ
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨induced f d, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨fun x _ => g x, rfl⟩

variable [MeasurableSpace (X × Y)]

/-- Only integrable losses enter the risk set. No regularity of the verdict or
policy is required separately. The map `act` takes a policy to its actions on X. -/
def expectedLosses (μ : Measure (X × Y)) (L : A → Y → ℝ) (act : D → X → A) : Set ℝ :=
  {r | ∃ d : D, Integrable (pointwiseLoss L (act d)) μ ∧
    (∫ p, pointwiseLoss L (act d) p ∂μ) = r}

theorem same_expected_losses (f : X → C) (L : A → Y → ℝ) (μ : Measure (X × Y)) :
    expectedLosses μ L (induced f) = expectedLosses μ L id := by
  ext r
  constructor
  · rintro ⟨d, hi, he⟩
    exact ⟨induced f d, hi, he⟩
  · rintro ⟨g, hi, he⟩
    exact ⟨fun x _ => g x, hi, he⟩

/-- Equality is unconditional, including for the convention on empty or
unbounded sets. For a nonempty, bounded-below set this is the optimal risk. -/
theorem same_infimum_risk (f : X → C) (L : A → Y → ℝ) (μ : Measure (X × Y)) :
    sInf (expectedLosses μ L (induced f)) = sInf (expectedLosses μ L id) :=
  congrArg sInf (same_expected_losses f L μ)

theorem common_optimal_risk (f : X → C) (L : A → Y → ℝ) (μ : Measure (X × Y))
    (hne : (expectedLosses μ L id).Nonempty) (hb : BddBelow (expectedLosses μ L id)) :
    IsGLB (expectedLosses μ L (induced f)) (sInf (expectedLosses μ L id)) := by
  rw [same_expected_losses]
  exact isGLB_csInf hne hb

end Information

/-! ### A verdict based on fresh evidence -/

section HiddenEvidence

variable {X : Type uX} {Z : Type uZ} {C : Type uC} {A : Type uA} {Y : Type uY}

/-- Both readers face the same joint law of ((report, hidden observation), outcome).
Only the first reader can use the verdict computed from the hidden observation. -/
def EvidenceAdvantage [MeasurableSpace ((X × Z) × Y)] (μ : Measure ((X × Z) × Y))
    (h : X × Z → C) (L : A → Y → ℝ) (d : X → C → A) : Prop :=
  IsProbabilityMeasure μ ∧ (∃ x z z', h (x, z) ≠ h (x, z')) ∧
    Integrable (fun p => L (d p.1.1 (h p.1)) p.2) μ ∧
    ∀ g : X → A, Integrable (fun p => L (g p.1.1) p.2) μ ∧
      (∫ p, L (d p.1.1 (h p.1)) p.2 ∂μ) < ∫ p, L (g p.1.1) p.2 ∂μ

/-- The report is constant. The hidden observation is a fair bit equal to the outcome. -/
noncomputable def bitLaw : Measure ((Unit × Bool) × Bool) :=
  (2 : ENNReal)⁻¹ • (Measure.dirac (((), false), false) + Measure.dirac (((), true), true))

def mistake (a y : Bool) : ℝ := if a = y then 0 else 1

theorem bitLaw_probability : IsProbabilityMeasure bitLaw := by
  constructor
  rw [bitLaw, Measure.smul_apply, smul_eq_mul, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem bitLaw_integrable (l : (Unit × Bool) × Bool → ℝ) : Integrable l bitLaw := by
  apply Integrable.smul_measure _ (by simp)
  exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

theorem bitLaw_integral (l : (Unit × Bool) × Bool → ℝ) :
    (∫ p, l p ∂bitLaw) = (2 : ℝ)⁻¹ * (l (((), false), false) + l (((), true), true)) := by
  rw [bitLaw, integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp

theorem hidden_loss : (∫ p, mistake p.1.2 p.2 ∂bitLaw) = 0 := by
  rw [bitLaw_integral]
  simp [mistake]

theorem report_only_loss (g : Unit → Bool) :
    (∫ p, mistake (g p.1.1) p.2 ∂bitLaw) = 1 / 2 := by
  rw [bitLaw_integral]
  cases h : g () <;> norm_num [mistake, h]

theorem hidden_evidence_strict :
    EvidenceAdvantage bitLaw Prod.snd mistake (fun _ b => b) := by
  refine ⟨bitLaw_probability, ⟨(), false, true, by decide⟩, bitLaw_integrable _, fun g =>
    ⟨bitLaw_integrable _, ?_⟩⟩
  rw [hidden_loss, report_only_loss]
  norm_num

theorem hidden_evidence_exists :
    ∃ (X Z C A Y : Type) (_ : MeasurableSpace ((X × Z) × Y)) (μ : Measure ((X × Z) × Y))
      (h : X × Z → C) (L : A → Y → ℝ) (d : X → C → A), EvidenceAdvantage μ h L d :=
  ⟨Unit, Bool, Bool, Bool, Bool, inferInstance, bitLaw, Prod.snd, mistake,
    fun _ b => b, hidden_evidence_strict⟩

end HiddenEvidence

/-! ## §5.2. Mean loss, the upper bound and the decision threshold -/

noncomputable def gain (m0 m1 : ℝ) : ℝ := m0 - m1

theorem gain_examples :
    (gain 7 5 = 2 ∧ 1 < gain 7 5) ∧ (gain 7 6.6 = 0.4 ∧ gain 7 6.6 ≤ 1) := by
  norm_num [gain]

theorem upper_bound_rule {V U ε : ℝ} (hV : V ≤ U) (hU : U ≤ ε) : V ≤ ε :=
  hV.trans hU

/-- The policy includes equality. Its arithmetic is valid even without the
study's restriction to positive thresholds. -/
theorem upper_bound_iff (U ε : ℝ) : (∀ V : ℝ, V ≤ U → V ≤ ε) ↔ U ≤ ε :=
  ⟨fun h => h U le_rfl, fun h _ hV => upper_bound_rule hV h⟩

/-- A comparison is unsettled if both decisions are consistent with the interval. -/
def Unsettled (lo hi ε : ℝ) : Prop :=
  (∃ V ∈ Set.Icc lo hi, V ≤ ε) ∧ (∃ V ∈ Set.Icc lo hi, ε < V)

theorem unsettled_iff (lo hi ε : ℝ) : Unsettled lo hi ε ↔ lo ≤ ε ∧ ε < hi := by
  constructor
  · rintro ⟨⟨_, hv, h⟩, ⟨_, hw, h'⟩⟩
    exact ⟨hv.1.trans h, lt_of_lt_of_le h' hw.2⟩
  · rintro ⟨hl, hh⟩
    have h := hl.trans hh.le
    exact ⟨⟨lo, ⟨le_rfl, h⟩, hl⟩, ⟨hi, ⟨h, le_rfl⟩, hh⟩⟩

theorem threshold_equality {lo U ε : ℝ} (h : U = ε) :
    (∀ V ∈ Set.Icc lo U, V ≤ ε) ∧ ¬ Unsettled lo U ε := by
  refine ⟨fun _ hv => upper_bound_rule hv.2 h.le, ?_⟩
  rw [unsettled_iff, h]
  simp

theorem interval_example : Unsettled 0.4 2 1 := by
  rw [unsettled_iff]
  norm_num

/-! ## Combined statement

The four fields of `cs_main` follow §§3.1, 3.2, 4 and 5.2. The appendix
statements are `methods.p1`, `actions.p2`, `actions.p3` and `information.p4`.
-/

structure MethodResults : Prop where
  rearrange : ∀ {n : ℕ} {v w : Fin n → Bool}, yesCount v = yesCount w →
    ∃ σ : Equiv.Perm (Fin n), v ∘ σ = w
  factorization : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool),
    Anonymous f ↔ ∃ R : ℕ → Bool, ∀ v, f v = R (yesCount v)
  p1 : ∀ {n k : ℕ}, 0 < k → k < n →
    ∃ R₁ R₂ : ℕ → Bool, (MonoCount n R₁ ∧ Unanimous n R₁) ∧
      (MonoCount n R₂ ∧ Unanimous n R₂) ∧ R₁ k ≠ R₂ k
  mixed : ∀ {n : ℕ} (v : Fin n → Bool), 0 < yesCount v → yesCount v < n →
    ∃ f g : (Fin n → Bool) → Bool,
      (Anonymous f ∧ MonotoneList f ∧ UnanimousList f) ∧
      (Anonymous g ∧ MonotoneList g ∧ UnanimousList g) ∧ f v = true ∧ g v = false

structure ActionResults : Prop where
  p2 : ∀ (m : ℕ) (R : ℕ → Bool), MonoCount (2 * m + 1) R ∧ Reverses (2 * m + 1) R ↔
    ∀ k ≤ 2 * m + 1, R k = decide (m < k)
  p3 : ∀ m : ℕ, ¬ ∃ R : ℕ → Bool, Reverses (2 * m) R
  odd : ∀ (m : ℕ) (f : (Fin (2 * m + 1) → Bool) → Bool),
    Anonymous f ∧ MonotoneList f ∧ NeutralList f ↔ f = majority
  even : ∀ m : ℕ, ¬ ∃ f : (Fin (2 * m) → Bool) → Bool,
    Anonymous f ∧ MonotoneList f ∧ NeutralList f
  separation : ∀ {n : ℕ}, 2 ≤ n → NonneutralExample (byCount (n := n) anyYes) ∧
    NonneutralExample (byCount (n := n) (allYes n))
  exampleVotes : ∀ σ : Equiv.Perm (Fin 3), majority (firstYes 3 2 ∘ σ) = true

structure InformationResults : Prop where
  p4 : ∀ {X : Type uX} {C : Type uC} {A : Type uA} (f : X → C),
    {g : X → A | ∃ d : X → C → A, ∀ x, d x (f x) = g x} = Set.univ
  bijection : ∀ {X : Type uX} {C : Type uC} {A : Type uA} (f : X → C),
    Function.Bijective (fun g : Set.range (induced (A := A) f) => g.val)
  pointwise : ∀ {X : Type uX} {C : Type uC} {A : Type uA} {Y : Type uY}
    (f : X → C) (L : A → Y → ℝ),
    Set.range (fun d : X → C → A => pointwiseLoss L (induced f d)) =
      Set.range (fun g : X → A => pointwiseLoss L g)
  expected : ∀ {X : Type uX} {C : Type uC} {A : Type uA} {Y : Type uY}
    [MeasurableSpace (X × Y)] (f : X → C) (L : A → Y → ℝ) (μ : Measure (X × Y)),
    expectedLosses μ L (induced f) = expectedLosses μ L id
  infimum : ∀ {X : Type uX} {C : Type uC} {A : Type uA} {Y : Type uY}
    [MeasurableSpace (X × Y)] (f : X → C) (L : A → Y → ℝ) (μ : Measure (X × Y)),
    sInf (expectedLosses μ L (induced f)) = sInf (expectedLosses μ L id)
  strict : ∃ (X Z C A Y : Type) (_ : MeasurableSpace ((X × Z) × Y)) (μ : Measure ((X × Z) × Y))
    (h : X × Z → C) (L : A → Y → ℝ) (d : X → C → A), EvidenceAdvantage μ h L d

structure GainResults : Prop where
  examples : (gain 7 5 = 2 ∧ 1 < gain 7 5) ∧ (gain 7 6.6 = 0.4 ∧ gain 7 6.6 ≤ 1)
  sound : ∀ {V U ε : ℝ}, V ≤ U → U ≤ ε → V ≤ ε
  equality : ∀ {lo U ε : ℝ}, U = ε → (∀ V ∈ Set.Icc lo U, V ≤ ε) ∧ ¬ Unsettled lo U ε
  interval : ∀ lo hi ε : ℝ, Unsettled lo hi ε ↔ lo ≤ ε ∧ ε < hi
  spanning : Unsettled 0.4 2 1

structure PaperResults : Prop where
  methods : MethodResults
  actions : ActionResults
  information : InformationResults.{uX, uC, uA, uY}
  comparison : GainResults

theorem cs_main : PaperResults.{uX, uC, uA, uY} where
  methods := {
    rearrange := perm_of_yesCount_eq
    factorization := anonymous_iff_count
    p1 := mixed_count
    mixed := mixed_list }
  actions := {
    p2 := odd_count
    p3 := tied_count
    odd := may_odd
    even := may_even
    separation := neutrality_separation
    exampleVotes := three_votes }
  information := {
    p4 := same_actions
    bijection := induced_bijective
    pointwise := same_pointwise_losses
    expected := same_expected_losses
    infimum := same_infimum_risk
    strict := hidden_evidence_exists }
  comparison := {
    examples := gain_examples
    sound := upper_bound_rule
    equality := threshold_equality
    interval := unsettled_iff
    spanning := interval_example }

end Proofs.Consciousness.CS_A1
