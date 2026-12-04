import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [7, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16972_aux

theorem PEqualNP.Outside.L_lib_16972 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17208154188484969733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16972_aux.witness, PEqualNP.Outside.L_lib_16972_aux.basis, by decide, ?_⟩
  decide +kernel
