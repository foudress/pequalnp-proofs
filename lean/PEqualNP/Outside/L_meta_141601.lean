import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141601_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [6, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141601_aux

theorem PEqualNP.Outside.L_meta_141601 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889382721492353024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141601_aux.witness, PEqualNP.Outside.L_meta_141601_aux.basis, by decide, ?_⟩
  decide +kernel
