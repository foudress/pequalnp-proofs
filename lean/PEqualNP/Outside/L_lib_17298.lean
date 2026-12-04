import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17298_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 11]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [13, 9]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.and, [16, 7]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17298_aux

theorem PEqualNP.Outside.L_lib_17298 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225219814029808724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17298_aux.witness, PEqualNP.Outside.L_lib_17298_aux.basis, by decide, ?_⟩
  decide +kernel
