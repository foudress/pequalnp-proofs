import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151517_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [6, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151517_aux

theorem PEqualNP.Outside.L_meta_151517 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3468053184564494335 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151517_aux.witness, PEqualNP.Outside.L_meta_151517_aux.basis, by decide, ?_⟩
  decide +kernel
