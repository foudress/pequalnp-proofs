import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17322_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17322_aux

theorem PEqualNP.Outside.L_lib_17322 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872295664718498866 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17322_aux.witness, PEqualNP.Outside.L_lib_17322_aux.basis, by decide, ?_⟩
  decide +kernel
