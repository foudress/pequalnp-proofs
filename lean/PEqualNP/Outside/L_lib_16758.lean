import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16758_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.and, [11, 7]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16758_aux

theorem PEqualNP.Outside.L_lib_16758 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8502609111933666528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16758_aux.witness, PEqualNP.Outside.L_lib_16758_aux.basis, by decide, ?_⟩
  decide +kernel
