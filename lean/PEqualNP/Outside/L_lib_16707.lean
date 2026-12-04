import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16707_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [15, 13]⟩,
    ⟨.and, [16, 7]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16707_aux

theorem PEqualNP.Outside.L_lib_16707 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1389838062636044 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16707_aux.witness, PEqualNP.Outside.L_lib_16707_aux.basis, by decide, ?_⟩
  decide +kernel
