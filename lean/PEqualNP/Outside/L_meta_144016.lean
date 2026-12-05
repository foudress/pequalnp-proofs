import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144016_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144016_aux

theorem PEqualNP.Outside.L_meta_144016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376293539582574591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144016_aux.witness, PEqualNP.Outside.L_meta_144016_aux.basis, by decide, ?_⟩
  decide +kernel
