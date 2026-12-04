import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [11, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17158_aux

theorem PEqualNP.Outside.L_lib_17158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17054266095859138560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17158_aux.witness, PEqualNP.Outside.L_lib_17158_aux.basis, by decide, ?_⟩
  decide +kernel
