import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144884_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144884_aux

theorem PEqualNP.Outside.L_meta_144884 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081988930259648375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_144884_aux.witness, PEqualNP.Outside.L_meta_144884_aux.basis, by decide, ?_⟩
  decide +kernel
