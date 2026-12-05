import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144640_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144640_aux

theorem PEqualNP.Outside.L_meta_144640 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280375465148364 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144640_aux.witness, PEqualNP.Outside.L_meta_144640_aux.basis, by decide, ?_⟩
  decide +kernel
