import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144844_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144844_aux

theorem PEqualNP.Outside.L_meta_144844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462601596108800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144844_aux.witness, PEqualNP.Outside.L_meta_144844_aux.basis, by decide, ?_⟩
  decide +kernel
