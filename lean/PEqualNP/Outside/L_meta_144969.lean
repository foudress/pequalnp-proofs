import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144969_aux

theorem PEqualNP.Outside.L_meta_144969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374385217763732992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_144969_aux.witness, PEqualNP.Outside.L_meta_144969_aux.basis, by decide, ?_⟩
  decide +kernel
