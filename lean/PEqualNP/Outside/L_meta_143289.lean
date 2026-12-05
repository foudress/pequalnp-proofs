import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143289_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143289_aux

theorem PEqualNP.Outside.L_meta_143289 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144035792785506304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143289_aux.witness, PEqualNP.Outside.L_meta_143289_aux.basis, by decide, ?_⟩
  decide +kernel
