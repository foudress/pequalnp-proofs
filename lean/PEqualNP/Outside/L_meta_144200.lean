import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144200_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144200_aux

theorem PEqualNP.Outside.L_meta_144200 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (384219206108778495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144200_aux.witness, PEqualNP.Outside.L_meta_144200_aux.basis, by decide, ?_⟩
  decide +kernel
