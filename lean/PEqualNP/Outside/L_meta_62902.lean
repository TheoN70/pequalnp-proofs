import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62902

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem ok0 : Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_62902

theorem PEqualNP.Outside.L_meta_62902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788069 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62902.C0, PEqualNP.Outside.L_meta_62902.ok0, by decide, by decide, by decide +kernel⟩
