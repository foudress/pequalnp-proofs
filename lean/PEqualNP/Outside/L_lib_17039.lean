import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17039_aux

theorem PEqualNP.Outside.L_lib_17039 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089694423460237378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17039_aux.witness, PEqualNP.Outside.L_lib_17039_aux.basis, by decide, ?_⟩
  decide +kernel
