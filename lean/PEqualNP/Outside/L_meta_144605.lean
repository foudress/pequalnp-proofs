import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144605_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144605_aux

theorem PEqualNP.Outside.L_meta_144605 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082226217778477296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144605_aux.witness, PEqualNP.Outside.L_meta_144605_aux.basis, by decide, ?_⟩
  decide +kernel
