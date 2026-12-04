import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17002_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [8, 11]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 12]⟩,
    ⟨.and, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17002_aux

theorem PEqualNP.Outside.L_lib_17002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18396359831675773088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17002_aux.witness, PEqualNP.Outside.L_lib_17002_aux.basis, by decide, ?_⟩
  decide +kernel
