import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17270_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.and, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17270_aux

theorem PEqualNP.Outside.L_lib_17270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204197766575088179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17270_aux.witness, PEqualNP.Outside.L_lib_17270_aux.basis, by decide, ?_⟩
  decide +kernel
