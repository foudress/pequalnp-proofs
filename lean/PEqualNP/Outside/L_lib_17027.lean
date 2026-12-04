import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17027_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17027_aux

theorem PEqualNP.Outside.L_lib_17027 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2166507192529762832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17027_aux.witness, PEqualNP.Outside.L_lib_17027_aux.basis, by decide, ?_⟩
  decide +kernel
