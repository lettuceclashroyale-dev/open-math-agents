import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.CategoryTheory.Linear.Basic


/-
Fritz--Westerbaan, arXiv:1907.04714v2, Lemma 3.2 and Corollary 3.3.

This file verifies the typed categorical deduction from the explicitly listed
standard C*-category facts. It does not construct the analytic C*-category
structure or derive these facts from Banach enrichment and the C*-identity.
In the intended interpretation, Contractive f means norm f <= 1, and le is
the usual positive order on each endomorphism C*-algebra. Objects X and Y
are arbitrary and are never identified.

Tested with Lean 4.33.1. Only Lean's standard library is needed.
-/
import Std

universe u v

namespace AYF2

/-- The elementary categorical, order, and contraction facts used in the proof.
The analytic interpretation of this interface is a separate obligation. -/
structure CStarCategoryFacts (Obj : Type u) where
  Hom : Obj → Obj → Type v
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  identity : (X : Obj) → Hom X X
  adjoint : {X Y : Obj} → Hom X Y → Hom Y X
  zero : {X Y : Obj} → Hom X Y
  sub : {X Y : Obj} → Hom X Y → Hom X Y → Hom X Y
  le : {X : Obj} → Hom X X → Hom X X → Prop
  Contractive : {X Y : Obj} → Hom X Y → Prop
  comp_assoc : ∀ {W X Y Z} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X),
    comp (comp f g) h = comp f (comp g h)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (identity Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (identity X) = f
  adjoint_comp : ∀ {X Y Z} (f : Hom Y Z) (g : Hom X Y),
    adjoint (comp f g) = comp (adjoint g) (adjoint f)
  adjoint_adjoint : ∀ {X Y} (f : Hom X Y), adjoint (adjoint f) = f
  adjoint_id : ∀ X, adjoint (identity X) = identity X
  adjoint_sub : ∀ {X Y} (f g : Hom X Y),
    adjoint (sub f g) = sub (adjoint f) (adjoint g)
  sub_comp : ∀ {X Y Z} (f g : Hom Y Z) (h : Hom X Y),
    comp (sub f g) h = sub (comp f h) (comp g h)
  comp_sub : ∀ {X Y Z} (f : Hom Y Z) (g h : Hom X Y),
    comp f (sub g h) = sub (comp f g) (comp f h)
  sub_self : ∀ {X Y} (f : Hom X Y), sub f f = zero
  sub_eq_zero : ∀ {X Y} (f g : Hom X Y), sub f g = zero → f = g
  le_antisymm : ∀ {X} (s t : Hom X X), le s t → le t s → s = t
  sandwich_mono : ∀ {X Y} (f : Hom X Y) (s t : Hom Y Y), le s t →
    le (comp (comp (adjoint f) s) f) (comp (comp (adjoint f) t) f)
  contractive_adjoint : ∀ {X Y} (f : Hom X Y), Contractive f → Contractive (adjoint f)
  contractive_bound : ∀ {X Y} (f : Hom X Y), Contractive f →
    le (comp (adjoint f) f) (identity X)
  adjoint_comp_eq_zero : ∀ {X Y} (f : Hom X Y),
    comp (adjoint f) f = zero → f = zero

variable {Obj : Type u} (C : CStarCategoryFacts.{u,v} Obj)

/-- A contractive right inverse is an isometry. -/
theorem right_inverse_isometry {X Y : Obj} (a : C.Hom X Y) (b : C.Hom Y X)
    (ha : C.Contractive a) (hb : C.Contractive b)
    (hab : C.comp a b = C.identity Y) :
    C.comp (C.adjoint b) b = C.identity Y := by
  have h := C.sandwich_mono b _ _ (C.contractive_bound a ha)
  have lower : C.le (C.identity Y) (C.comp (C.adjoint b) b) := by
    simpa only [← C.comp_assoc, ← C.adjoint_comp, hab,
      C.adjoint_id, C.id_comp, C.comp_id] using h
  exact C.le_antisymm _ _ (C.contractive_bound b hb) lower

/-- Lemma 3.2, with arbitrary source and target objects. -/
theorem lemma_3_2 {X Y : Obj} (a : C.Hom X Y) (b : C.Hom Y X)
    (ha : C.Contractive a) (hb : C.Contractive b)
    (hab : C.comp a b = C.identity Y) :
    C.comp (C.adjoint b) b = C.identity Y ∧ a = C.adjoint b := by
  have hbb := right_inverse_isometry C a b ha hb hab
  have hadj : C.comp (C.adjoint b) (C.adjoint a) = C.identity Y := by
    rw [← C.adjoint_comp, hab, C.adjoint_id]
  have haa : C.comp a (C.adjoint a) = C.identity Y := by
    have h := right_inverse_isometry C (C.adjoint b) (C.adjoint a)
      (C.contractive_adjoint b hb) (C.contractive_adjoint a ha) hadj
    simpa only [C.adjoint_adjoint] using h
  have hdiff : C.comp (C.sub a (C.adjoint b))
      (C.adjoint (C.sub a (C.adjoint b))) = C.zero := by
    rw [C.adjoint_sub, C.adjoint_adjoint, C.comp_sub, C.sub_comp, C.sub_comp]
    rw [haa, hadj, hab, hbb, C.sub_self]
  have hzero : C.sub a (C.adjoint b) = C.zero := by
    have h := C.adjoint_comp_eq_zero (C.adjoint (C.sub a (C.adjoint b)))
    rw [C.adjoint_adjoint] at h
    have hd := h hdiff
    have hd' := congrArg C.adjoint hd
    have hz : C.adjoint (C.zero : C.Hom Y X) = C.zero := by
      have hs := C.adjoint_sub (C.zero : C.Hom Y X) C.zero
      simpa only [C.sub_self] using hs
    simpa only [C.adjoint_adjoint, hz] using hd'
  exact ⟨hbb, C.sub_eq_zero _ _ hzero⟩

/-- Corollary 3.3. Both unitary equations are supplied explicitly. -/
theorem corollary_3_3 {X Y : Obj} (a : C.Hom X Y) (b : C.Hom Y X)
    (ha : C.Contractive a) (hb : C.Contractive b)
    (hab : C.comp a b = C.identity Y) (hba : C.comp b a = C.identity X) :
    C.comp (C.adjoint a) a = C.identity X ∧
    C.comp a (C.adjoint a) = C.identity Y := by
  have h := (lemma_3_2 C a b ha hb hab).2
  have hadj : C.adjoint a = b := by
    rw [h, C.adjoint_adjoint]
  exact ⟨by rw [hadj, hba], by rw [hadj, hab]⟩

end AYF2


/-!
Fritz--Westerbaan, arXiv:1907.04714v2, Definitions 2.1--2.2 and
Lemma 3.2 / Corollary 3.3.

The hom spaces are arbitrary complex Banach spaces. Endomorphism algebras
are constructed from categorical composition, and all order properties
used by the final proofs are derived from these analytic assumptions.
-/

noncomputable section

open CategoryTheory
open scoped CStarAlgebra


namespace AYF2.Analytic

variable (C : Type u) [Category.{v} C]
  [∀ X Y : C, NormedAddCommGroup (X ⟶ Y)]
  [∀ X Y : C, NormedSpace ℂ (X ⟶ Y)]

/-- A C*-category as in Definitions 2.1--2.2 of Fritz--Westerbaan.
The definiteness requirement in Definition 2.1 follows from `norm_sq`. -/
class CStarCategory where
  complete : ∀ X Y : C, CompleteSpace (X ⟶ Y)
  add_comp : ∀ {X Y Z : C} (f g : X ⟶ Y) (h : Y ⟶ Z),
    (f + g) ≫ h = f ≫ h + g ≫ h
  comp_add : ∀ {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z),
    f ≫ (g + h) = f ≫ g + f ≫ h
  smul_comp : ∀ {X Y Z : C} (r : ℂ) (f : X ⟶ Y) (g : Y ⟶ Z),
    (r • f) ≫ g = r • (f ≫ g)
  comp_smul : ∀ {X Y Z : C} (r : ℂ) (f : X ⟶ Y) (g : Y ⟶ Z),
    f ≫ (r • g) = r • (f ≫ g)
  norm_comp_le : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    ‖f ≫ g‖ ≤ ‖f‖ * ‖g‖
  adjoint : {X Y : C} → (X ⟶ Y) → (Y ⟶ X)
  adjoint_add : ∀ {X Y : C} (f g : X ⟶ Y),
    adjoint (f + g) = adjoint f + adjoint g
  adjoint_smul : ∀ {X Y : C} (r : ℂ) (f : X ⟶ Y),
    adjoint (r • f) = star r • adjoint f
  adjoint_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    adjoint (f ≫ g) = adjoint g ≫ adjoint f
  adjoint_adjoint : ∀ {X Y : C} (f : X ⟶ Y), adjoint (adjoint f) = f
  adjoint_id : ∀ X : C, adjoint (𝟙 X) = 𝟙 X
  positive_factor : ∀ {X Y : C} (f : X ⟶ Y),
    ∃ g : X ⟶ X, f ≫ adjoint f = g ≫ adjoint g
  norm_sq : ∀ {X Y : C} (f : X ⟶ Y), ‖f ≫ adjoint f‖ = ‖f‖ * ‖f‖

attribute [instance] CStarCategory.complete

variable {C} [CStarCategory C]

abbrev adjoint {X Y : C} (f : X ⟶ Y) : Y ⟶ X := CStarCategory.adjoint f

instance preadditive : Preadditive C where
  homGroup X Y := (inferInstance : AddCommGroup (X ⟶ Y))
  add_comp _ _ _ := CStarCategory.add_comp
  comp_add _ _ _ := CStarCategory.comp_add

instance linear : Linear ℂ C where
  homModule X Y := (inferInstance : Module ℂ (X ⟶ Y))
  smul_comp _ _ _ := CStarCategory.smul_comp
  comp_smul _ _ _ f r g := CStarCategory.comp_smul r f g

@[simp] theorem adjoint_zero {X Y : C} : adjoint (0 : X ⟶ Y) = 0 := by
  apply add_left_cancel (a := adjoint (0 : X ⟶ Y))
  simpa only [zero_add, add_zero] using
    (CStarCategory.adjoint_add (0 : X ⟶ Y) 0).symm

@[simp] theorem adjoint_sub {X Y : C} (f g : X ⟶ Y) :
    adjoint (f - g) = adjoint f - adjoint g := by
  have neg (h : X ⟶ Y) : adjoint (-h) = -adjoint h := by
    have he := CStarCategory.adjoint_add h (-h)
    rw [add_neg_cancel] at he
    change adjoint 0 = adjoint h + adjoint (-h) at he
    rw [adjoint_zero] at he
    exact eq_neg_of_add_eq_zero_right he.symm
  simpa only [sub_eq_add_neg, neg] using CStarCategory.adjoint_add f (-g)

@[simp] theorem norm_adjoint {X Y : C} (f : X ⟶ Y) : ‖adjoint f‖ = ‖f‖ := by
  have lower {P Q : C} (g : P ⟶ Q) : ‖g‖ ≤ ‖adjoint g‖ := by
    by_cases hg : g = 0
    · simpa only [hg, norm_zero] using norm_nonneg (adjoint (0 : P ⟶ Q))
    · have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
      exact le_of_mul_le_mul_left
        ((CStarCategory.norm_sq g).symm.trans_le (CStarCategory.norm_comp_le g (adjoint g))) hn
  exact le_antisymm (by simpa only [CStarCategory.adjoint_adjoint] using lower (adjoint f))
    (lower f)

instance endNormedAddCommGroup (X : C) : NormedAddCommGroup (End X) :=
  inferInstanceAs (NormedAddCommGroup (X ⟶ X))

instance endNormedSpace (X : C) : NormedSpace ℂ (End X) :=
  inferInstanceAs (NormedSpace ℂ (X ⟶ X))

instance endNormedRing (X : C) : NormedRing (End X) where
  __ := (inferInstance : Ring (End X))
  __ := endNormedAddCommGroup X
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le f g := by
    change ‖g ≫ f‖ ≤ ‖f‖ * ‖g‖
    simpa only [mul_comm] using CStarCategory.norm_comp_le g f

instance endStar (X : C) : Star (End X) := ⟨adjoint⟩

instance endStarRing (X : C) : StarRing (End X) where
  star_involutive := CStarCategory.adjoint_adjoint
  star_mul f g := CStarCategory.adjoint_comp g f
  star_add := CStarCategory.adjoint_add

instance endNormedAlgebra (X : C) : NormedAlgebra ℂ (End X) where
  __ := (inferInstance : Algebra ℂ (End X))
  norm_smul_le := norm_smul_le

instance endStarModule (X : C) : StarModule ℂ (End X) where
  star_smul := CStarCategory.adjoint_smul

instance endCStarRing (X : C) : CStarRing (End X) where
  norm_mul_self_le f := (CStarCategory.norm_sq f).symm.le

instance endCStarAlgebra (X : C) : CStarAlgebra (End X) where
  __ := endNormedRing X
  __ := endStarRing X
  __ := endNormedAlgebra X
  __ := endStarModule X
  __ := endCStarRing X
  __ := (inferInstance : CompleteSpace (X ⟶ X))

instance endPartialOrder (X : C) : PartialOrder (End X) :=
  CStarAlgebra.spectralOrder (End X)

instance endStarOrderedRing (X : C) : StarOrderedRing (End X) :=
  CStarAlgebra.spectralOrderedRing (End X)

/-- Cross-object adjoint products are positive in their source endomorphism algebra. -/
theorem adjoint_product_nonneg {X Y : C} (f : X ⟶ Y) :
    (0 : End X) ≤ End.of (f ≫ adjoint f) := by
  obtain ⟨g, hg⟩ := CStarCategory.positive_factor f
  rw [hg]
  exact star_mul_self_nonneg (End.of g)

/-- Conjugation preserves the endomorphism orders across arbitrary objects. -/
theorem sandwich_mono {X Y : C} (f : X ⟶ Y) (s t : End Y) (h : s ≤ t) :
    End.of (f ≫ s ≫ adjoint f) ≤ End.of (f ≫ t ≫ adjoint f) := by
  obtain ⟨g, hg⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr h)
  rw [← sub_nonneg]
  have hp := adjoint_product_nonneg (f ≫ g)
  convert hp using 1
  change f ≫ t ≫ adjoint f - f ≫ s ≫ adjoint f =
    (f ≫ g) ≫ adjoint (f ≫ g)
  rw [CStarCategory.adjoint_comp]
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp]
  change f ≫ (t - s) ≫ adjoint f = _
  rw [hg]
  change f ≫ (g ≫ adjoint g) ≫ adjoint f =
    (f ≫ g) ≫ (adjoint g ≫ adjoint f)
  simp only [Category.assoc]

/-- The C*-identity and the positive endomorphism order bound each contraction. -/
theorem contractive_bound {X Y : C} (f : X ⟶ Y) (hf : ‖f‖ ≤ 1) :
    End.of (f ≫ adjoint f) ≤ (1 : End X) := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (adjoint_product_nonneg f)).mp
  rw [CStarCategory.norm_sq]
  exact (mul_le_mul hf hf (norm_nonneg f) zero_le_one).trans_eq (one_mul 1)

/-- Definiteness of arbitrary hom-space adjoint products follows from the C*-identity. -/
theorem adjoint_product_eq_zero {X Y : C} (f : X ⟶ Y)
    (hf : f ≫ adjoint f = 0) : f = 0 := by
  have hn : ‖f‖ * ‖f‖ = 0 := by rw [← CStarCategory.norm_sq, hf, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)

/-- The analytic C*-category supplies every fact used by the elementary deduction. -/
def facts : AYF2.CStarCategoryFacts C where
  Hom X Y := X ⟶ Y
  comp f g := g ≫ f
  identity X := 𝟙 X
  adjoint := adjoint
  zero := 0
  sub f g := f - g
  le s t := (End.of s) ≤ End.of t
  Contractive f := ‖f‖ ≤ 1
  comp_assoc f g h := (Category.assoc h g f).symm
  id_comp f := Category.comp_id f
  comp_id f := Category.id_comp f
  adjoint_comp f g := CStarCategory.adjoint_comp g f
  adjoint_adjoint := CStarCategory.adjoint_adjoint
  adjoint_id := CStarCategory.adjoint_id
  adjoint_sub := adjoint_sub
  sub_comp f g h := Preadditive.comp_sub h f g
  comp_sub f g h := Preadditive.sub_comp g h f
  sub_self := sub_self
  sub_eq_zero f g := sub_eq_zero.mp
  le_antisymm s t := le_antisymm
  sandwich_mono f s t h := by
    simpa only [Category.assoc] using sandwich_mono f (End.of s) (End.of t) h
  contractive_adjoint f hf := by simpa only [norm_adjoint] using hf
  contractive_bound := contractive_bound
  adjoint_comp_eq_zero := adjoint_product_eq_zero

/-- Fritz--Westerbaan Lemma 3.2 for arbitrary C*-categories. -/
theorem lemma_3_2 {X Y : C} (a : X ⟶ Y) (b : Y ⟶ X)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : b ≫ a = 𝟙 Y) :
    b ≫ adjoint b = 𝟙 Y ∧ a = adjoint b :=
  AYF2.lemma_3_2 (facts (C := C)) (X := X) (Y := Y) a b ha hb hab

/-- Fritz--Westerbaan Corollary 3.3 for arbitrary C*-categories. -/
theorem corollary_3_3 {X Y : C} (u : X ≅ Y)
    (hu : ‖u.hom‖ ≤ 1) (hi : ‖u.inv‖ ≤ 1) :
    u.hom ≫ adjoint u.hom = 𝟙 X ∧ adjoint u.hom ≫ u.hom = 𝟙 Y :=
  AYF2.corollary_3_3 (facts (C := C)) (X := X) (Y := Y) u.hom u.inv hu hi
    u.inv_hom_id u.hom_inv_id

end AYF2.Analytic

#print axioms AYF2.Analytic.lemma_3_2
#print axioms AYF2.Analytic.corollary_3_3
