import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145361_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145361_aux

theorem PEqualNP.Outside.L_meta_145361 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148826386708890885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145361_aux.witness, PEqualNP.Outside.L_meta_145361_aux.basis, by decide, ?_⟩
  decide +kernel
