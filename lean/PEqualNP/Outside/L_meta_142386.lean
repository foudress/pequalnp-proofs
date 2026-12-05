import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142386_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142386_aux

theorem PEqualNP.Outside.L_meta_142386 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299236778831751855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142386_aux.witness, PEqualNP.Outside.L_meta_142386_aux.basis, by decide, ?_⟩
  decide +kernel
