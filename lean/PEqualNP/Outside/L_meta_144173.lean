import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144173_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [0, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144173_aux

theorem PEqualNP.Outside.L_meta_144173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18084954905075755690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144173_aux.witness, PEqualNP.Outside.L_meta_144173_aux.basis, by decide, ?_⟩
  decide +kernel
