import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141166_aux

theorem PEqualNP.Outside.L_meta_141166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505391943188480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨PEqualNP.Outside.L_meta_141166_aux.witness, PEqualNP.Outside.L_meta_141166_aux.basis, by decide, ?_⟩
  decide +kernel
