import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [8, 2]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143336_aux

theorem PEqualNP.Outside.L_meta_143336 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574427654361755824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143336_aux.witness, PEqualNP.Outside.L_meta_143336_aux.basis, by decide, ?_⟩
  decide +kernel
