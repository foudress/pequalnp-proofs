import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144195_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [0, 6]⟩], 7⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144195_aux

theorem PEqualNP.Outside.L_meta_144195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818334185269930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144195_aux.witness, PEqualNP.Outside.L_meta_144195_aux.basis, by decide, ?_⟩
  decide +kernel
