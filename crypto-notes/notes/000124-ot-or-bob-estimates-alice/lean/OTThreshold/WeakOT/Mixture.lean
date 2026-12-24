import OTThreshold.PlainCommunication.LessNoisy
import OTThreshold.PlainCommunication.Plain

/-! # A public choice between two sources -/

noncomputable section
namespace OTThreshold

variable {X Y : Type} {w : ℝ}

/-- A sample of `S` with probability `w`, and otherwise one of `S'`. Both parties see which it is. -/
def Source.mix (w : ℝ) (S S' : Source X Y) : Source X Y where
  ViewA := S.ViewA ⊕ S'.ViewA
  ViewB := S.ViewB ⊕ S'.ViewB
  views := (coin w).bind fun first =>
    bif first then S.views.map fun v => (.inl v.1, .inl v.2) else S'.views.map fun v => (.inr v.1, .inr v.2)
  outA := Sum.elim S.outA S'.outA
  outB := Sum.elim S.outB S'.outB

variable (nonneg : 0 ≤ w) (le_one : w ≤ 1)
include nonneg le_one

private theorem average_le {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') : w * a + (1 - w) * b ≤ w * a' + (1 - w) * b' := by
  have := sub_nonneg.2 le_one
  gcongr

theorem Source.IsWeakOT.mix {S S' : Source Sent Received} {p q ε p' q' ε' : ℝ} (h : S.IsWeakOT p q ε)
    (h' : S'.IsWeakOT p' q' ε') :
    (S.mix w S').IsWeakOT (w * p + (1 - w) * p') (w * q + (1 - w) * q') (w * ε + (1 - w) * ε') where
  sender := adv_le fun f hf => (ex_coin nonneg le_one _).trans_le <| average_le nonneg le_one
    ((le_adv S.forSender fun v => hf (Sum.inl v)).trans h.sender)
    ((le_adv S'.forSender fun v => hf (Sum.inr v)).trans h'.sender)
  receiver := adv_le fun f hf => (ex_coin nonneg le_one _).trans_le <| average_le nonneg le_one
    ((le_adv S.forReceiver fun v => hf (Sum.inl v.1, v.2)).trans h.receiver)
    ((le_adv S'.forReceiver fun v => hf (Sum.inr v.1, v.2)).trans h'.receiver)
  error := (ex_coin nonneg le_one _).trans_le (average_le nonneg le_one h.error h'.error)

theorem IsPlain.mix {S S' : Source X Y} (h : IsPlain S.views) (h' : IsPlain S'.views) : IsPlain (S.mix w S').views := by
  obtain ⟨Z, ζ, a, b, zA, zB, h⟩ := h
  obtain ⟨Z', ζ', a', b', zA', zB', h'⟩ := h'
  refine ⟨Z ⊕ Z', (coin w).bind fun first => bif first then ζ.map .inl else ζ'.map .inr,
    Sum.elim (fun z => (a z).map .inl) fun z => (a' z).map .inr, Sum.elim (fun z => (b z).map .inl) fun z => (b' z).map .inr,
    Sum.map zA zA', Sum.map zB zB', fun φ => (ex_coin nonneg le_one _).trans (.trans ?_ (ex_coin nonneg le_one _).symm)⟩
  exact congrArg₂ (w * · + (1 - w) * ·) (h fun z x z' y => φ (.inl z) (.inl x) (.inl z') (.inl y))
    (h' fun z x z' y => φ (.inr z) (.inr x) (.inr z') (.inr y))

theorem Source.RevealsMore.mix {S T S' T' : Source X Y} (h : S.RevealsMore T) (h' : S'.RevealsMore T') :
    (S.mix w S').RevealsMore (T.mix w T') where
  alice f :=
    let ⟨g, hg⟩ := h.alice fun v => f (.inl v)
    let ⟨g', hg'⟩ := h'.alice fun v => f (.inr v)
    ⟨Sum.elim g g', fun Q hQ => (ex_coin nonneg le_one _).trans_le <|
      (average_le nonneg le_one (hg Q hQ) (hg' Q hQ)).trans_eq (.symm (ex_coin nonneg le_one _))⟩
  bob f :=
    let ⟨g, hg⟩ := h.bob fun v => f (.inl v)
    let ⟨g', hg'⟩ := h'.bob fun v => f (.inr v)
    ⟨Sum.elim g g', fun Q hQ => (ex_coin nonneg le_one _).trans_le <|
      (average_le nonneg le_one (hg Q hQ) (hg' Q hQ)).trans_eq (.symm (ex_coin nonneg le_one _))⟩

end OTThreshold
