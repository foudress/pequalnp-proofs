import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145562_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145562_aux

theorem PEqualNP.Outside.L_meta_145562 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764695485390542080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145562_aux.witness, PEqualNP.Outside.L_meta_145562_aux.basis, by decide, ?_⟩
  decide +kernel
