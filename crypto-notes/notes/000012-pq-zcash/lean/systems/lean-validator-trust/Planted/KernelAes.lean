import Planted.KernelFacts
import Validator.ValidatorParts.AesRounds
import Validator.ValidatorProofs.Const
/-! For the command fast: the box of AES as a table, products in F and the maps phi, phiInv on natural numbers. -/
namespace ByteValidator.Kernel
def box : Nat := 0x16bb54b00f2d99416842e6bf0d89a18cdf2855cee9871e9b948ed9691198f8e19e1dc186b95735610ef6034866b53e708a8bbd4b1f74dde8c6b4a61c2e2578ba08ae7a65eaf4566ca94ed58d6d37c8e779e4959162acd3c25c2406490a3a32e0db0b5ede14b8ee4688902a22dc4f816073195d643d7ea7c41744975fec130ccdd2f3ff1021dab6bcf5389d928f40a351a89f3c507f02f94585334d43fbaaefd0cf584c4a39becb6a5bb1fc20ed00d153842fe329b3d63b52a05a6e1b1a2c830975b227ebe28012079a059618c323c7041531d871f1e5a534ccf73f362693fdb7c072a49cafa2d4adf04759fa7dc982ca76abd7fe2b670130c56f6bf27b777c63
def _root_.Fast.ByteValidator.sbox (a : Byte) : Byte := .ofNat _ (Nat.shiftRight box (Nat.mul 8 a.1))
theorem _root_.Same.ByteValidator.sbox : @sbox = @Fast.ByteValidator.sbox := sbox_eq_fast.trans (funext (by decide +kernel))
def _root_.Fast.ByteValidator.phi (a : F) : F := .ofNat (spanN ZEN a.toNat)
theorem _root_.Same.ByteValidator.phi : @phi = @Fast.ByteValidator.phi := funext fun a => (F.ofNat_toNat _).symm.trans (congrArg _ (toNat_lin rfl a))
def _root_.Fast.ByteValidator.phiInv (a : F) : F := .ofNat (spanN ZIN a.toNat)
theorem _root_.Same.ByteValidator.phiInv : @phiInv = @Fast.ByteValidator.phiInv := funext fun a => (F.ofNat_toNat _).symm.trans (congrArg _ (toNat_lin rfl a))
noncomputable def _root_.Fast.ByteValidator.F.mul (a b : F) : F := .ofNat (F.mulN a.toNat b.toNat)
theorem _root_.Same.ByteValidator.F.mul : @F.mul = @Fast.ByteValidator.F.mul := funext fun a => funext fun b => (F.ofNat_toNat _).symm.trans (congrArg _ (F.toNat_mul a b))
def _root_.Fast.ByteValidator.xt := @Fast.xt
theorem _root_.Same.ByteValidator.xt : @xt = @Fast.ByteValidator.xt := xt_eq_fast
fast Fast.aes
noncomputable def _root_.Fast.ByteValidator.aes := @_root_.Fast.ByteValidator.Fast.aes
theorem _root_.Same.ByteValidator.aes : @aes = @Fast.ByteValidator.aes := aes_eq_fast.trans Same.ByteValidator.Fast.aes
fast vk lk
end ByteValidator.Kernel
