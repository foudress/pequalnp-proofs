import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17154_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17154_aux

theorem PEqualNP.Outside.L_lib_17154 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (935692968137326592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17154_aux.witness, PEqualNP.Outside.L_lib_17154_aux.basis, by decide, ?_⟩
  decide +kernel
