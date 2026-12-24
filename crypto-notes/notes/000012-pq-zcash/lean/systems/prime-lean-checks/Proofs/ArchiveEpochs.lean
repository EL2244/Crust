import Proofs.HistoryInterface
/-! Epochs and stamps of an archive. -/
namespace PrimeDesign.BuilderHist
variable {c : Cfg} {E : Env} {C : Ev → Prop} {B : List Blk}
/-- A stamp with its height. -/
abbrev Sp := Nat × W × List W
def Real (B : List Blk) (x : Sp) : Prop := ∃ b, B[x.1]? = some b ∧ x.2 ∈ b
theorem ep_mono {a b : Nat} (h1 : a ≤ b) : c.ep a ≤ c.ep b := Nat.div_le_div_right h1
theorem ep_step (t : Nat) : c.ep t ≤ c.ep (t - 1) + 1 := by
  cases t with
  | zero => simp
  | succ t => simp only [Cfg.ep, Nat.add_sub_cancel, Nat.succ_div]; split <;> omega
theorem ep_le (t : Nat) : c.ep t ≤ t := Nat.div_le_self _ _
theorem emax_lt : c.emax < 2 ^ 32 := by
  have : 2 ^ (32 - c.lgE) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos (32 - c.lgE)
  unfold Cfg.emax; omega
theorem run_name {Hi : Hist} {s} (r : Run c Hi E C B s) : ∀ x, Real B x → Ok E C (name c .tg x.2.2) x.2.1 := by
  induction r with
  | nil => rintro x ⟨b, u, _⟩; simp at u
  | snoc _ _ hn _ ih =>
    rintro x ⟨b, u, v⟩
    rcases List.mem_append.mp (List.mem_of_getElem? u) with w | w
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem w; exact ih (i, x.2) ⟨b, hi, v⟩
    · obtain rfl := List.mem_singleton.mp w; exact (hn _ v).1
theorem filed_iff {t x} : Filed B t x ↔ ∃ y, Real B (t, y) ∧ x ∈ y.2 := by
  simp only [Filed, Real, Blk.words, List.mem_flatMap]
  exact ⟨fun ⟨b, u, y, v, w⟩ => ⟨y, ⟨b, u, v⟩, w⟩, fun ⟨y, ⟨b, u, v⟩, w⟩ => ⟨b, u, y, v, w⟩⟩
abbrev Named (c : Cfg) (E : Env) (C : Ev → Prop) (B : List Blk) : Prop := ∀ x, Real B x → Ok E C (name c .tg x.2.2) x.2.1
end PrimeDesign.BuilderHist
