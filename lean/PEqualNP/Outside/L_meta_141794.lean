import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141794_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141794_aux

theorem PEqualNP.Outside.L_meta_141794 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080877104708452352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_141794_aux.witness, PEqualNP.Outside.L_meta_141794_aux.basis, by decide, ?_⟩
  decide +kernel
