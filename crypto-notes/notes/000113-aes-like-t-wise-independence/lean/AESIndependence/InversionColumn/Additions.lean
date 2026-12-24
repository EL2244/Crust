import AESIndependence.InversionColumn.Degree
import AESIndependence.InversionColumn.Notation
import AESIndependence.InversionColumn.Spans

/-!
# Adding functions of one word to the others

These maps commute with one another, and a permutation of the chosen word only changes which function is added. The
quadratic ones form the paper's group `Z`.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv

variable {F : Type} [Field F] {a : ℕ} {o : Fin a} {v : Fin a → F} {g : Perm (Fin a → F)}

variable (F a) in
/-- The group `GL_a(q)` of the invertible maps of a column that are linear over the field. -/
def fieldLinearGroup : Subgroup (Perm (Fin a → F)) := (MulAction.toPermHom ((Fin a → F) ≃ₗ[F] Fin a → F) _).range

theorem mem_fieldLinearGroup : g ∈ fieldLinearGroup F a ↔
    (∀ x y, g (x + y) = g x + g y) ∧ ∀ (c : F) x, g (c • x) = c • g x :=
  ⟨by rintro ⟨L, rfl⟩; exact ⟨map_add L, map_smul L⟩,
    fun h => ⟨{ g with map_add' := h.1, map_smul' := h.2 }, rfl⟩⟩

theorem smul_mem_quadratic {h : F → F} (hh : h ∈ quadratic F F) (v : Fin a → F) :
    (fun z => h z • v) ∈ quadratic F (Fin a → F) :=
  (mem_quadratic.1 hh).map ((smulAddHom F _).flip v)

variable [CharP F 2]

/-- `additions o h` adds `h (x o)` to all the words of `x` but word `o`. -/
def additions (o : Fin a) : Involutions (F → Fin a → F) (Perm (Fin a → F)) where
  toFun h := Function.Involutive.toPerm (fun x j => if j = o then x j else x j + h (x o) j) fun x => funext fun j => by
    by_cases hj : j = o <;> simp [hj, add_assoc, CharTwo.add_self_eq_zero]
  map_add h h' := Equiv.ext fun x => funext fun j => by
    by_cases hj : j = o <;> simp [Function.Involutive.toPerm, hj, add_assoc, add_comm (h _ _)]
  add_self _ := funext fun _ => funext fun _ => CharTwo.add_self_eq_zero _

theorem additions_apply (h : F → Fin a → F) (x : Fin a → F) (j : Fin a) :
    additions o h x j = if j = o then x j else x j + h (x o) j := rfl

theorem additions_smul (hv : v o = 0) (h : F → F) (x : Fin a → F) :
    additions o (fun z => h z • v) x = x + h (x o) • v := by
  ext j
  by_cases hj : j = o <;> simp [additions_apply, hj, hv]

theorem additions_mul_onWord (ℓ : F ≃+ F) (π : Perm F) (h : F → Fin a → F) :
    additions o h * onWord o ℓ π = onWord o ℓ π * additions o fun z => h (ℓ (π (ℓ.symm z))) := by
  ext x j
  by_cases hj : j = o <;> simp [additions_apply, onWord_apply, hj]

variable (F) in
/-- The group `Z`, which adds any quadratic functions of word `o` to the other words. -/
def quadraticAdditions (o : Fin a) : Subgroup (Perm (Fin a → F)) := (additions o).span (quadratic F (Fin a → F))

/-- The group `Z_v`, which adds a quadratic function of word `o` times the vector `v`. -/
def quadraticAlong (o : Fin a) (v : Fin a → F) : Subgroup (Perm (Fin a → F)) :=
  (additions o).span ((fun (h : F → F) z => h z • v) '' quadratic F F)

theorem quadraticAlong_le : quadraticAlong o v ≤ quadraticAdditions F o :=
  span_mono fun _ ⟨_, hh, eq⟩ => eq ▸ smul_mem_quadratic hh v

/-- `along o ℓ ζ v h` adds `ζ (h y)` times the vector `v`, where `y = ℓ⁻¹ (x o)` is the output of the inversion. -/
def along (o : Fin a) (ℓ ζ : F ≃+ F) (v : Fin a → F) : Involutions (F → F) (Perm (Fin a → F)) where
  toFun h := additions o fun z => ζ (h (ℓ.symm z)) • v
  map_add h h' := by rw [← Involutions.map_add]; simp only [Pi.add_apply, map_add, add_smul]; rfl
  add_self _ := funext fun _ => CharTwo.add_self_eq_zero _

variable {ℓ ζ : F ≃+ F}

theorem along_eq (h : F → F) : along o ℓ ζ v h = additions o fun z => ζ (h (ℓ.symm z)) • v := rfl

theorem along_apply (hv : v o = 0) (h : F → F) (x : Fin a → F) : along o ℓ ζ v h x = x + ζ (h (ℓ.symm (x o))) • v :=
  additions_smul hv (fun z => ζ (h (ℓ.symm z))) x

theorem along_mul_onWord (π : Perm F) (h : F → F) :
    along o ℓ ζ v h * onWord o ℓ π = onWord o ℓ π * along o ℓ ζ v (h ∘ π) := by
  simp [along_eq, additions_mul_onWord]

/-- Linear maps of the bits do not change which functions are quadratic. -/
theorem along_span_quadratic : (along o ℓ ζ v).span (quadratic F F) = quadraticAlong o v := by
  have closed {h : F → F} (hh : h ∈ quadratic F F) (ℓ ζ : F ≃+ F) : (fun z => ζ (h (ℓ z))) ∈ quadratic F F :=
    mem_quadratic.2 <| (((mem_quadratic.1 hh).comp ℓ.toAddMonoidHom 0).map ζ.toAddMonoidHom).congr fun z => by simp
  refine le_antisymm ((Involutions.span_le _).2 fun h hh => ?_) ((Involutions.span_le _).2 ?_)
  · exact (additions o).mem_span (Set.mem_image_of_mem (fun (h : F → F) z => h z • v) (closed hh ℓ.symm ζ))
  rintro _ ⟨h, hh, rfl⟩
  simpa [along_eq] using (along o ℓ ζ v).mem_span (B := quadratic F F) (closed hh ℓ ζ.symm)

end AESIndependence.InversionColumn
