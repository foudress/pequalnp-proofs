import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144389_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144389_aux

theorem PEqualNP.Outside.L_meta_144389 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370447797669392624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144389_aux.witness, PEqualNP.Outside.L_meta_144389_aux.basis, by decide, ?_⟩
  decide +kernel
