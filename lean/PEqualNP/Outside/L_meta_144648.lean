import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144648_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144648_aux

theorem PEqualNP.Outside.L_meta_144648 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403495980815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144648_aux.witness, PEqualNP.Outside.L_meta_144648_aux.basis, by decide, ?_⟩
  decide +kernel
