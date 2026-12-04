import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16506_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16506_aux

theorem PEqualNP.Outside.L_lib_16506 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465784052919107571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16506_aux.witness, PEqualNP.Outside.L_lib_16506_aux.basis, by decide, ?_⟩
  decide +kernel
