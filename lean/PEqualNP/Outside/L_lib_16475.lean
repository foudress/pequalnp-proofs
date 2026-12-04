import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 11]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16475_aux

theorem PEqualNP.Outside.L_lib_16475 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6076759597132610728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16475_aux.witness, PEqualNP.Outside.L_lib_16475_aux.basis, by decide, ?_⟩
  decide +kernel
