import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68042

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [3, 14]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [18, 12]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.or, [23, 19]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [22, 24]⟩], 26⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_68042

theorem PEqualNP.Outside.L_meta_68042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39260010952 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68042.C0, PEqualNP.Outside.L_meta_68042.ok0, by decide, by decide, by decide +kernel⟩
