import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17215_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.or, [11, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17215_aux

theorem PEqualNP.Outside.L_lib_17215 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17699426914113369911 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_17215_aux.witness, PEqualNP.Outside.L_lib_17215_aux.basis, by decide, ?_⟩
  decide +kernel
