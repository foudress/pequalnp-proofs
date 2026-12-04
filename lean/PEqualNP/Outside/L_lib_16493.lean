import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16493_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16493_aux

theorem PEqualNP.Outside.L_lib_16493 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084769465467142743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16493_aux.witness, PEqualNP.Outside.L_lib_16493_aux.basis, by decide, ?_⟩
  decide +kernel
