import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [10, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [1, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17003_aux

theorem PEqualNP.Outside.L_lib_17003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1984614311132412 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17003_aux.witness, PEqualNP.Outside.L_lib_17003_aux.basis, by decide, ?_⟩
  decide +kernel
